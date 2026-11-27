import SSSP.Primitives.TreeVertexPass

/-! Parent-first component-root propagation from the retained marked-bit array. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def storedCompTopStep {k : ℕ} (F : RootedForest k) (marked : Fin (k+1) → Bool)
    (v : Fin (k+1)) (table : Fin (k+1) → Fin (k+1)) : Comp (Fin (k+1) → Fin (k+1)) :=
  Comp.bind (Comp.emit .arrayRead (F.augment.parent v)) fun entry =>
  Comp.bind (Comp.emit .branch entry) fun entry =>
    match entry with
    | none => Comp.emit .arrayWrite (Function.update table v v)
    | some p =>
      Comp.bind (Comp.emit .arrayRead (marked p)) fun boundary =>
      Comp.bind (Comp.emit .branch boundary) fun boundary =>
      Comp.bind (if boundary then Comp.pure v else Comp.emit .arrayRead (table p)) fun top =>
        Comp.emit .arrayWrite (Function.update table v top)

@[simp] theorem storedCompTopStep_val {k : ℕ} (F : RootedForest k) (marked : Fin (k+1) → Bool)
    (v : Fin (k+1)) (table : Fin (k+1) → Fin (k+1)) :
    (storedCompTopStep F marked v table).val = Function.update table v
      (match F.augment.parent v with
       | none => v
       | some p => if marked p then v else table p) := by
  cases hp : F.augment.parent v with
  | none => simp [storedCompTopStep,Comp.bind_val',Comp.emit_val,hp]
  | some p =>
    cases hm : marked p <;> simp [storedCompTopStep,Comp.bind_val',Comp.emit_val,hp,hm]

theorem storedCompTopStep_cost {k : ℕ} (F : RootedForest k) (marked : Fin (k+1) → Bool)
    (v : Fin (k+1)) (table : Fin (k+1) → Fin (k+1)) :
    (storedCompTopStep F marked v table).cost ≤ 6 := by
  cases hp : F.augment.parent v with
  | none => simp [storedCompTopStep,hp,Comp.bind_cost',Comp.emit_cost]
  | some p =>
    simp only [storedCompTopStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hp]
    split_ifs <;> simp only [Comp.pure_cost,Comp.emit_cost] <;> omega

noncomputable def buildStoredCompTop {k : ℕ} (F : RootedForest k) (B : ℕ)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v}) :
    Comp {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v} := by
  let order := buildTreeParentOrder F.augment
  let run := runVertexPass (storedCompTopStep F marked.val) order.val.vertices (fun v => v)
  have hc : ∀ v table,(∀ d,F.augment.parent v=some d → table d=compTop F B d) →
      (storedCompTopStep F marked.val v table).val v=compTop F B v := by
    intro v table htable
    rw [storedCompTopStep_val,Function.update_self,compTop]
    cases hp : F.augment.parent v with
    | none => rfl
    | some p => simp only [marked.property,hp];split_ifs <;> simp_all
  have he := runVertexPass_correct (storedCompTopStep F marked.val)
    (fun d v => F.augment.parent v=some d) (compTop F B) hc
    (by intro v table z hz;rw [storedCompTopStep_val,Function.update_of_ne hz])
    order.val.vertices.idxOf (fun d v hp => order.val.before v d hp) order.val.vertices (parentOrder_sorted order.val)
    (fun v => v) (by
      intro v hv
      exact False.elim (hv (order.val.perm.mem_iff.mpr (List.mem_finRange v))))
  exact {
    val := ⟨run.val,fun v => congrFun he v⟩
    trace := order.trace++run.trace }

theorem buildStoredCompTop_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v}) :
    (buildStoredCompTop F B marked).cost ≤ 27*(k+1)+1 := by
  let order := buildTreeParentOrder F.augment
  have ho := buildTreeParentOrder_cost F.augment
  have hr := runVertexPass_cost (storedCompTopStep F marked.val) (fun _ => 6)
    (storedCompTopStep_cost F marked.val) order.val.vertices (fun v => v)
  have hlen := parentOrder_length order.val
  have hh : (order.val.vertices.map (fun _ => 6)).sum=6*order.val.vertices.length := by
    induction order.val.vertices with
    | nil => rfl
    | cons v rest ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega
  rw [hh,hlen] at hr
  unfold buildStoredCompTop
  simp only [Comp.cost,List.length_append]
  change order.cost+(runVertexPass (storedCompTopStep F marked.val) order.val.vertices (fun v => v)).cost ≤ _
  change order.cost≤21*(k+1)+1 at ho
  omega

/-- Read the actual parent of each returned component top. -/
def buildStoredCompParents {k : ℕ} (F : RootedForest k)
    (tops : Fin (k+1) → Fin (k+1)) :
    List (Fin (k+1)) → (Fin (k+1) → Fin (k+1)) → Comp (Fin (k+1) → Fin (k+1))
  | [],out => Comp.pure out
  | v::rest,out =>
    Comp.bind (Comp.emit .arrayRead (tops v)) fun top =>
    Comp.bind (Comp.emit .arrayRead (F.augment.parent top)) fun parent =>
    Comp.bind (Comp.emit .branch parent) fun parent =>
    Comp.bind (Comp.emit .arrayWrite (Function.update out v (parent.getD (Fin.last k)))) fun next =>
      buildStoredCompParents F tops rest next

theorem buildStoredCompParents_val {k : ℕ} (F : RootedForest k)
    (tops : Fin (k+1) → Fin (k+1)) (vertices : List (Fin (k+1)))
    (out : Fin (k+1) → Fin (k+1)) (v : Fin (k+1)) :
    (buildStoredCompParents F tops vertices out).val v=
      if v∈vertices then (F.augment.parent (tops v)).getD (Fin.last k) else out v := by
  induction vertices generalizing out with
  | nil => simp [buildStoredCompParents]
  | cons w rest ih =>
    simp only [buildStoredCompParents,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : v∈rest
    · simp [hm]
    · by_cases he : v=w
      · subst w;simp [hm]
      · simp [hm,he]

@[simp] theorem buildStoredCompParents_cost {k : ℕ} (F : RootedForest k)
    (tops : Fin (k+1) → Fin (k+1)) (vertices : List (Fin (k+1)))
    (out : Fin (k+1) → Fin (k+1)) :
    (buildStoredCompParents F tops vertices out).cost=4*vertices.length := by
  induction vertices generalizing out with
  | nil => rfl
  | cons w rest ih =>
    simp only [buildStoredCompParents,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

end SSSP.Primitives
