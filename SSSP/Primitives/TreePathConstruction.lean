import SSSP.Primitives.TreeHeightConstruction

/-! Propagate heavy-path tops and materialize the ladder-position array. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def storedPathTopStep {n : ℕ} (F : RootedForest n) (heavy : Fin n → Option (Fin n))
    (v : Fin n) (table : Fin n → Fin n) : Comp (Fin n → Fin n) :=
  Comp.bind (Comp.emit .arrayRead (F.parent v)) fun entry =>
  Comp.bind (Comp.emit .branch entry) fun entry =>
    match entry with
    | none => Comp.emit .arrayWrite (Function.update table v v)
    | some p =>
      Comp.bind (Comp.emit .arrayRead (heavy p)) fun child =>
      Comp.bind (Comp.emit .wordCmp (decide (child=some v))) fun same =>
      Comp.bind (if same then Comp.emit .arrayRead (table p) else Comp.pure v) fun top =>
        Comp.emit .arrayWrite (Function.update table v top)

@[simp] theorem storedPathTopStep_val {n : ℕ} (F : RootedForest n)
    (heavy : Fin n → Option (Fin n)) (v : Fin n) (table : Fin n → Fin n) :
    (storedPathTopStep F heavy v table).val=Function.update table v
      (match F.parent v with
       | none => v
       | some p => if heavy p=some v then table p else v) := by
  cases hp : F.parent v with
  | none => simp [storedPathTopStep,Comp.bind_val',Comp.emit_val,hp]
  | some p =>
    by_cases hm : heavy p=some v <;> simp [storedPathTopStep,Comp.bind_val',Comp.emit_val,hp,hm]

theorem storedPathTopStep_cost {n : ℕ} (F : RootedForest n)
    (heavy : Fin n → Option (Fin n)) (v : Fin n) (table : Fin n → Fin n) :
    (storedPathTopStep F heavy v table).cost≤6 := by
  cases hp : F.parent v with
  | none => simp [storedPathTopStep,Comp.bind_cost',Comp.emit_cost,hp]
  | some p =>
    by_cases hm : heavy p=some v <;>
      simp [storedPathTopStep,Comp.bind_cost',Comp.emit_cost,hp,hm]

noncomputable def buildStoredPathTops {n : ℕ} (F : RootedForest n)
    (heavy : {table : Fin n → Option (Fin n) // ∀ v,table v=heavyChild F v}) :
    Comp {table : Fin n → Fin n // ∀ v,table v=pathTopOf F v} := by
  let order := buildTreeParentOrder F
  let run := runVertexPass (storedPathTopStep F heavy.val) order.val.vertices (fun v => v)
  have hc : ∀ v table,(∀ d,F.parent v=some d → table d=pathTopOf F d) →
      (storedPathTopStep F heavy.val v table).val v=pathTopOf F v := by
    intro v table htable
    rw [storedPathTopStep_val,Function.update_self,pathTopOf]
    cases hp : F.parent v with
    | none => rfl
    | some p => simp only [hp,heavy.property];split_ifs <;> simp_all
  have he := runVertexPass_correct (storedPathTopStep F heavy.val)
    (fun d v => F.parent v=some d) (pathTopOf F) hc
    (by intro v table z hz;rw [storedPathTopStep_val,Function.update_of_ne hz])
    order.val.vertices.idxOf (fun d v hp => order.val.before v d hp)
    order.val.vertices (parentOrder_sorted order.val) (fun v => v) (by
      intro v hv
      exact False.elim (hv (order.val.perm.mem_iff.mpr (List.mem_finRange v))))
  exact {
    val := ⟨run.val,fun v => congrFun he v⟩
    trace := order.trace++run.trace }

theorem buildStoredPathTops_cost {n : ℕ} (F : RootedForest n)
    (heavy : {table : Fin n → Option (Fin n) // ∀ v,table v=heavyChild F v}) :
    (buildStoredPathTops F heavy).cost≤27*n+1 := by
  let order := buildTreeParentOrder F
  have ho := buildTreeParentOrder_cost F
  have hr := runVertexPass_cost (storedPathTopStep F heavy.val) (fun _ => 6)
    (storedPathTopStep_cost F heavy.val) order.val.vertices (fun v => v)
  have hlen := parentOrder_length order.val
  have hh : (order.val.vertices.map (fun _ => 6)).sum=6*order.val.vertices.length := by
    induction order.val.vertices with
    | nil => rfl
    | cons v rest ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega
  rw [hh,hlen] at hr
  unfold buildStoredPathTops
  simp only [Comp.cost,List.length_append]
  change order.cost+(runVertexPass (storedPathTopStep F heavy.val) order.val.vertices (fun v => v)).cost ≤ _
  change order.cost≤21*n+1 at ho
  omega

def storedLadderPosition {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (tops : Fin n → Fin n) (v : Fin n) : Comp ℕ :=
  Comp.bind (Comp.emit .arrayRead (tops v)) fun top =>
  Comp.bind (Comp.emit .arrayRead (height top)) fun height =>
  Comp.bind (Comp.emit .wordAdd (height+1)) fun length =>
  Comp.bind (Comp.emit .arrayRead (F.depth top)) fun topDepth =>
  Comp.bind (Comp.emit .wordCmp (decide (length≤topDepth))) fun shorter =>
  Comp.bind (Comp.emit .arrayRead (F.depth v)) fun depth =>
  Comp.bind (Comp.emit .wordSub (depth-topDepth)) fun below =>
    Comp.emit .wordAdd ((if shorter then length else topDepth)+below)

@[simp] theorem storedLadderPosition_val {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (tops : Fin n → Fin n) (v : Fin n) :
    (storedLadderPosition F height tops v).val=
      min (height (tops v)+1) (F.depth (tops v))+(F.depth v-F.depth (tops v)) := by
  by_cases h : height (tops v)+1≤F.depth (tops v)
  · simp [storedLadderPosition,Comp.bind_val',Comp.emit_val,h,min_eq_left h]
    omega
  · simp [storedLadderPosition,Comp.bind_val',Comp.emit_val,h,min_eq_right (by omega : F.depth (tops v)≤height (tops v)+1)]
    omega

@[simp] theorem storedLadderPosition_cost {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (tops : Fin n → Fin n) (v : Fin n) :
    (storedLadderPosition F height tops v).cost=8 := rfl

def fillStoredLadderPositions {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (tops : Fin n → Fin n) :
    List (Fin n) → (Fin n → ℕ) → Comp (Fin n → ℕ)
  | [],out => Comp.pure out
  | v::rest,out =>
    Comp.bind (storedLadderPosition F height tops v) fun position =>
    Comp.bind (Comp.emit .arrayWrite (Function.update out v position)) fun next =>
      fillStoredLadderPositions F height tops rest next

theorem fillStoredLadderPositions_val {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (tops : Fin n → Fin n) (vertices : List (Fin n))
    (out : Fin n → ℕ) (v : Fin n) :
    (fillStoredLadderPositions F height tops vertices out).val v=
      if v∈vertices then min (height (tops v)+1) (F.depth (tops v))+
        (F.depth v-F.depth (tops v)) else out v := by
  induction vertices generalizing out with
  | nil => simp [fillStoredLadderPositions]
  | cons w rest ih =>
    simp only [fillStoredLadderPositions,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : v∈rest
    · simp [hm]
    · by_cases he : v=w
      · subst w;simp [hm]
      · simp [hm,he]

@[simp] theorem fillStoredLadderPositions_cost {n : ℕ} (F : RootedForest n)
    (height : Fin n → ℕ) (tops : Fin n → Fin n) (vertices : List (Fin n))
    (out : Fin n → ℕ) : (fillStoredLadderPositions F height tops vertices out).cost=9*vertices.length := by
  induction vertices generalizing out with
  | nil => rfl
  | cons w rest ih =>
    simp only [fillStoredLadderPositions,Comp.bind_cost',storedLadderPosition_cost,
      Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

end SSSP.Primitives
