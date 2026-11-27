import SSSP.Routing.StoredSampleRecords
import SSSP.Primitives.StoredPrefixOffsets

/-! Concatenate retained rows by copying each cell exactly once, and build one
stored offset table by a counted prefix scan. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

private noncomputable def copyStoredRows {B : ℕ} {α : Type} (rows : Fin B → List α) :
    List (Fin B) → Array α → Comp (Array α)
  | [],out =>Comp.pure out
  | row::rest,out =>
    Comp.bind (Comp.emit .arrayRead (rows row)) fun values =>
    Comp.bind (copySampleInput values out) fun next =>copyStoredRows rows rest next

private theorem copyStoredRows_val {B : ℕ} {α : Type} (rows : Fin B → List α)
    (todo : List (Fin B)) (out : Array α) :
    (copyStoredRows rows todo out).val.toList=out.toList++todo.flatMap rows := by
  induction todo generalizing out with
  | nil =>simp [copyStoredRows]
  | cons row rest ih =>
    simp only [copyStoredRows,Comp.bind_val',Comp.emit_val,ih,copySampleInput_val,
      List.flatMap_cons,List.append_assoc]

private theorem copyStoredRows_cost {B : ℕ} {α : Type} (rows : Fin B → List α)
    (todo : List (Fin B)) (out : Array α) :
    (copyStoredRows rows todo out).cost=todo.length+2*(todo.map (fun row =>(rows row).length)).sum := by
  induction todo generalizing out with
  | nil =>simp [copyStoredRows]
  | cons row rest ih =>
    simp only [copyStoredRows,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,copySampleInput_cost,
      ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

noncomputable def buildStoredConcatTables {B : ℕ} {α : Type} (rows : Fin B → List α) :
    Comp (List α × (Fin B → ℕ)) :=
  let initial :=Comp.emit .arrayWrite (#[] : Array α)
  let copied :=copyStoredRows rows (List.finRange B) initial.val
  let offsets :=buildStoredPrefixOffsets (fun row =>(rows row).length)
  let result :=Comp.emitN .arrayRead copied.val.size copied.val.toList
  ⟨(result.val,offsets.val),initial.trace++copied.trace++offsets.trace++result.trace⟩

theorem buildStoredConcatTables_val {B : ℕ} {α : Type} (rows : Fin B → List α) :
    (buildStoredConcatTables rows).val=
      ((List.finRange B).flatMap rows,fun b =>((List.finRange B).take b.val |>.map (fun row =>(rows row).length)).sum) := by
  apply Prod.ext
  · change (copyStoredRows rows (List.finRange B) #[]).val.toList=_
    simpa only [Array.toList_empty,List.nil_append] using copyStoredRows_val rows (List.finRange B) #[]
  · funext b
    exact buildStoredPrefixOffsets_val _ b

theorem buildStoredConcatTables_cost {B : ℕ} {α : Type} (rows : Fin B → List α) :
    (buildStoredConcatTables rows).cost=5*B+3*((List.finRange B).flatMap rows).length+1 := by
  have size : (copyStoredRows rows (List.finRange B) #[]).val.size=((List.finRange B).flatMap rows).length := by
    have h :=congrArg List.length (copyStoredRows_val rows (List.finRange B) #[])
    simpa only [Array.length_toList,Array.toList_empty,List.nil_append] using h
  have sumLength : ((List.finRange B).map (fun row =>(rows row).length)).sum=((List.finRange B).flatMap rows).length :=
    (List.length_flatMap ..).symm
  unfold buildStoredConcatTables
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_singleton,List.length_replicate]
  change (1+(copyStoredRows rows (List.finRange B) #[]).cost+
    (buildStoredPrefixOffsets (fun row =>(rows row).length)).cost+
    (copyStoredRows rows (List.finRange B) #[]).val.size)=_
  rw [copyStoredRows_cost,buildStoredPrefixOffsets_cost,List.length_finRange,size,sumLength]
  omega
end SSSP.Routing
