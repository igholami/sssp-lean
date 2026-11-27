import SSSP.Primitives.TerminalForestPruningPacking
import SSSP.Primitives.KeptForestConstruction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  (data : RetainedPacking F terminal) (rewired : KeptForest.ComputedKeptForest F data.marks.retained)

/-- Convert an actually loaded retained raw-parent ID through the stored dense
inverse index. No calendar, ancestry, component or finite-set search occurs. -/
noncomputable def readDenseParent (v : Fin rawK) : Comp (Option (Fin data.size)) :=
  let loaded:=Comp.emitN .arrayRead 2 (rewired.forest.parent v)
  let selected:=Comp.emit .wordCmp loaded.val.isSome
  let branch:=Comp.emit .branch selected.val
  let result : Comp (Option (Fin data.size)) :=
    if hsome : branch.val=true then
      let p:=loaded.val.get hsome
      have hp : rewired.forest.parent v=some p := (Option.some_get hsome).symm
      have hkeep : data.marks.retained p=true :=
        (KeptForest.rewiredParent_spec F data.marks.retained v p ((rewired.parent_eq v).symm.trans hp)).2.1
      let identifier:=Comp.emitN .arrayRead 2 (data.identifier p hkeep)
      {val:=some identifier.val,trace:=identifier.trace}
    else Comp.pure none
  {val:=result.val,trace:=loaded.trace++selected.trace++branch.trace++result.trace}

theorem readDenseParent_spec (v : Fin rawK) :
    ((readDenseParent data rewired v).val.map data.embed)=rewired.forest.parent v := by
  cases hp : rewired.forest.parent v with
  | none=>simp only [readDenseParent,Comp.emitN_val,Comp.emit_val,hp,Option.isSome_none,
      Bool.false_eq_true,↓reduceDIte,Comp.pure_val,Option.map_none]
  | some p=>simp only [readDenseParent,Comp.emitN_val,Comp.emit_val,hp,Option.isSome_some,
      ↓reduceDIte,Option.get_some,Option.map_some,data.embed_identifier]

theorem readDenseParent_cost (v : Fin rawK) : (readDenseParent data rewired v).cost≤6 := by
  unfold readDenseParent
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,List.length_nil,List.length_replicate]
  split_ifs with h <;> simp [h,Comp.cost,Comp.emitN,Comp.pure]

structure DenseForestArrays (size : ℕ) where
  parent : Fin size→Option (Fin size)
  depth : Fin size→ℕ
  height : Fin size→ℝ

noncomputable def copyDenseForest (rawHeight : Fin rawK→ℝ) :
    List (Fin data.size)→DenseForestArrays data.size→Comp (DenseForestArrays data.size)
  | [],out=>Comp.pure out
  | i::is,out=>
      let raw:=Comp.emit .arrayRead (data.embed i)
      let parent:=readDenseParent data rewired raw.val
      let depth:=Comp.emit .arrayRead (rewired.forest.depth raw.val)
      let height:=Comp.emit .arrayRead (rawHeight raw.val)
      let written:=Comp.emitN .arrayWrite 4 {
        parent:=Function.update out.parent i parent.val
        depth:=Function.update out.depth i depth.val
        height:=Function.update out.height i height.val }
      let rest:=copyDenseForest rawHeight is written.val
      {val:=rest.val,trace:=raw.trace++parent.trace++depth.trace++height.trace++written.trace++rest.trace}

theorem copyDenseForest_val (rawHeight : Fin rawK→ℝ) (is : List (Fin data.size))
    (out : DenseForestArrays data.size) (i : Fin data.size) :
    ((copyDenseForest data rewired rawHeight is out).val.parent i,
      (copyDenseForest data rewired rawHeight is out).val.depth i,
      (copyDenseForest data rewired rawHeight is out).val.height i)=
      if i∈is then ((readDenseParent data rewired (data.embed i)).val,
        rewired.forest.depth (data.embed i),rawHeight (data.embed i))
      else (out.parent i,out.depth i,out.height i) := by
  induction is generalizing out with
  | nil=>simp [copyDenseForest]
  | cons j js ih=>
      simp only [copyDenseForest,Comp.emit_val,Comp.emitN_val,ih]
      by_cases hi : i∈js
      · simp only [hi,List.mem_cons,or_true,↓reduceIte]
      · by_cases he : i=j
        · subst i;simp only [hi,List.mem_cons_self,↓reduceIte,Function.update_self]
        · simp only [hi,List.mem_cons,he,false_or,↓reduceIte,Function.update_of_ne he]

theorem copyDenseForest_cost (rawHeight : Fin rawK→ℝ) (is : List (Fin data.size))
    (out : DenseForestArrays data.size) : (copyDenseForest data rewired rawHeight is out).cost≤13*is.length := by
  induction is generalizing out with
  | nil=>rfl
  | cons i is ih=>
      let next : DenseForestArrays data.size := {
        parent:=Function.update out.parent i (readDenseParent data rewired (data.embed i)).val
        depth:=Function.update out.depth i (rewired.forest.depth (data.embed i))
        height:=Function.update out.height i (rawHeight (data.embed i)) }
      have hr:=ih next
      have hp:=readDenseParent_cost data rewired (data.embed i)
      simp only [copyDenseForest,Comp.cost,List.length_append,Comp.emit,Comp.emitN,
        List.length_cons,List.length_nil,List.length_replicate]
      change 1+(readDenseParent data rewired (data.embed i)).cost+1+1+4+
        (copyDenseForest data rewired rawHeight is next).cost≤13*(is.length+1)
      omega
end SSSP.Primitives.TerminalForestPruning
