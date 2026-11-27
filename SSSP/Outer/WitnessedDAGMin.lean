import SSSP.Primitives.WitnessedMinima
import SSSP.Outer.DAGPropagation

/-! Actual DAG minimum propagation carrying the selected seed record pointer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

def witnessTableValue {α : Type} {n : ℕ} (labels : Fin n → WitnessedMinimum α) : Fin n → WithTop ℝ :=
  fun v =>WitnessedMinimum.value (labels v)

@[simp] theorem witnessTableValue_update {α : Type} {n : ℕ}
    (labels : Fin n → WitnessedMinimum α) (v : Fin n) (key : WitnessedMinimum α) :
    witnessTableValue (Function.update labels v key)=
      Function.update (witnessTableValue labels) v (WitnessedMinimum.value key) := by
  funext u
  by_cases h : u=v <;> simp [witnessTableValue,h,Function.update_of_ne]

noncomputable def relaxWitnessTargets {α : Type} {n : ℕ} (d : WitnessedMinimum α) :
    List (Fin n) → (Fin n → WitnessedMinimum α) → Comp (Fin n → WitnessedMinimum α)
  | [],labels =>Comp.pure labels
  | v::rest,labels =>
    Comp.bind (Comp.emit .arrayRead (labels v)) fun old =>
    Comp.bind (compWitnessMin old d) fun value =>
    Comp.bind (Comp.emit .arrayWrite (Function.update labels v value)) fun next =>
      relaxWitnessTargets d rest next

theorem relaxWitnessTargets_value {α : Type} {n : ℕ} (d : WitnessedMinimum α)
    (targets : List (Fin n)) (labels : Fin n → WitnessedMinimum α) :
    witnessTableValue (relaxWitnessTargets d targets labels).val=
      (relaxMinTargets (WitnessedMinimum.value d) targets (witnessTableValue labels)).val := by
  induction targets generalizing labels with
  | nil =>rfl
  | cons v rest ih =>
    simp only [relaxWitnessTargets,relaxMinTargets,Comp.bind_val',Comp.emit_val,
      KeyEntry.compWithTopMin_val]
    rw [ih,witnessTableValue_update,compWitnessMin_value]
    rfl

theorem relaxWitnessTargets_cost {α : Type} {n : ℕ} (d : WitnessedMinimum α)
    (targets : List (Fin n)) (labels : Fin n → WitnessedMinimum α) :
    (relaxWitnessTargets d targets labels).cost ≤ 9*targets.length := by
  induction targets generalizing labels with
  | nil =>rfl
  | cons v rest ih =>
    have hm:=compWitnessMin_cost (labels v) d
    simp only [relaxWitnessTargets,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    have hr:=ih (Function.update labels v (compWitnessMin (labels v) d).val)
    omega

noncomputable def sweepWitnessMin {α : Type} (G : Digraph) :
    List (Fin G.k) → (Fin G.k → WitnessedMinimum α) → Comp (Fin G.k → WitnessedMinimum α)
  | [],labels =>Comp.pure labels
  | u::rest,labels =>
    Comp.bind (Comp.emit .arrayRead (labels u)) fun value =>
    Comp.bind (Comp.emit .arrayRead (G.adj u)) fun adjacent =>
    Comp.bind (relaxWitnessTargets value adjacent labels) fun next =>sweepWitnessMin G rest next

theorem sweepWitnessMin_value {α : Type} (G : Digraph) (order : List (Fin G.k))
    (labels : Fin G.k → WitnessedMinimum α) :
    witnessTableValue (sweepWitnessMin G order labels).val=
      (sweepMin G order (witnessTableValue labels)).val := by
  induction order generalizing labels with
  | nil =>rfl
  | cons u rest ih =>
    simp only [sweepWitnessMin,sweepMin,Comp.bind_val',Comp.emit_val]
    rw [ih,relaxWitnessTargets_value]
    rfl

theorem sweepWitnessMin_cost {α : Type} (G : Digraph) (order : List (Fin G.k))
    (labels : Fin G.k → WitnessedMinimum α) :
    (sweepWitnessMin G order labels).cost ≤
      2*order.length+9*(order.map (fun u =>(G.adj u).length)).sum := by
  induction order generalizing labels with
  | nil =>rfl
  | cons u rest ih =>
    have hr:=relaxWitnessTargets_cost (labels u) (G.adj u) labels
    have ht:=ih (relaxWitnessTargets (labels u) (G.adj u) labels).val
    simp only [sweepWitnessMin,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Every stored pointer originated at an actual seed that can reach this vertex. -/
def WitnessSeedOrigin {α : Type} (G : Digraph)
    (seeds labels : Fin G.k → WitnessedMinimum α) : Prop :=
  ∀v w id,labels v=some (w,id) →∃s,seeds s=some (w,id) ∧G.Reachable s v

theorem relaxWitnessTargets_origin {α : Type} (G : Digraph)
    (seeds labels : Fin G.k → WitnessedMinimum α) (d : WitnessedMinimum α)
    (targets : List (Fin G.k)) (hl : WitnessSeedOrigin G seeds labels)
    (hd : ∀v∈targets,∀w id,d=some (w,id) →∃s,seeds s=some (w,id) ∧G.Reachable s v) :
    WitnessSeedOrigin G seeds (relaxWitnessTargets d targets labels).val := by
  induction targets generalizing labels with
  | nil =>exact hl
  | cons u rest ih =>
    simp only [relaxWitnessTargets,Comp.bind_val',Comp.emit_val]
    apply ih
    · intro v w id hv
      by_cases he : v=u
      · subst v
        rw [Function.update_self] at hv
        rcases compWitnessMin_selects (labels u) d with hm|hm
        · exact hl u w id (hm.symm.trans hv)
        · exact hd u List.mem_cons_self w id (hm.symm.trans hv)
      · rw [Function.update_of_ne he] at hv
        exact hl v w id hv
    · intro v hv
      exact hd v (List.mem_cons_of_mem _ hv)

theorem sweepWitnessMin_origin {α : Type} (G : Digraph)
    (order : List (Fin G.k)) (seeds labels : Fin G.k → WitnessedMinimum α)
    (hl : WitnessSeedOrigin G seeds labels) :
    WitnessSeedOrigin G seeds (sweepWitnessMin G order labels).val := by
  induction order generalizing labels with
  | nil =>exact hl
  | cons u rest ih =>
    simp only [sweepWitnessMin,Comp.bind_val',Comp.emit_val]
    apply ih
    apply relaxWitnessTargets_origin G seeds labels (labels u) (G.adj u) hl
    intro v hv w id h
    obtain ⟨s,hs,hr⟩:=hl u w id h
    exact ⟨s,hs,G.reachable_step hr hv⟩

noncomputable def propagateWitnessDAGMin {α : Type} (G : Digraph) (hdag : G.IsDAG)
    (seeds : Fin G.k → WitnessedMinimum α) : Comp (Fin G.k → WitnessedMinimum α) :=
  Comp.bind (topoSortDAG G hdag) fun order =>sweepWitnessMin G order seeds

@[simp] theorem propagateWitnessDAGMin_value {α : Type} (G : Digraph) (hdag : G.IsDAG)
    (seeds : Fin G.k → WitnessedMinimum α) :
    witnessTableValue (propagateWitnessDAGMin G hdag seeds).val=
      (propagateDAGMin G hdag (witnessTableValue seeds)).val := by
  simp only [propagateWitnessDAGMin,propagateDAGMin,Comp.bind_val',sweepWitnessMin_value]

theorem propagateWitnessDAGMin_origin {α : Type} (G : Digraph) (hdag : G.IsDAG)
    (seeds : Fin G.k → WitnessedMinimum α) :
    WitnessSeedOrigin G seeds (propagateWitnessDAGMin G hdag seeds).val := by
  apply sweepWitnessMin_origin
  intro v w id h
  exact ⟨v,h,G.reachable_refl v⟩

theorem propagateWitnessDAGMin_cost {α : Type} (G : Digraph) (hdag : G.IsDAG)
    (seeds : Fin G.k → WitnessedMinimum α) :
    (propagateWitnessDAGMin G hdag seeds).cost ≤ 8*G.k+17*G.l+1 := by
  let order:=(topoSortDAG G hdag).val
  have hp:=(topoSortDAG_correct G hdag).1
  have hl : order.length=G.k :=by simpa only [List.length_finRange] using hp.length_eq
  have hs : (order.map (fun u =>(G.adj u).length)).sum=∑u : Fin G.k,(G.adj u).length :=by
    rw [←List.sum_ofFn,List.ofFn_eq_map]
    exact (hp.map (fun u =>(G.adj u).length)).sum_eq
  have hsum:=G.adj_sum_len
  have ht:=topoSortDAG_cost_le G hdag
  have hw:=sweepWitnessMin_cost G order seeds
  unfold propagateWitnessDAGMin
  rw [Comp.bind_cost']
  change (topoSortDAG G hdag).cost+(sweepWitnessMin G order seeds).cost ≤ _
  rw [hl,hs] at hw
  omega

end SSSP.Outer
