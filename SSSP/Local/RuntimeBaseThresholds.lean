import SSSP.Local.RuntimeOutgoingConstruction
import SSSP.Outer.MaxTableConstruction

/-! Incoming/outgoing base thresholds on runtime block identifiers, copied into
actual state arrays before the pointwise maximum pass. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

noncomputable def copyRuntimeBlockValues {n b : ℕ} (block : Fin n → Fin b) (values : Fin b → WithTop ℝ) :
    List (Fin n) → Comp (Fin n → WithTop ℝ)
  | [] => Comp.emitN .arrayWrite n (fun _=>⊤)
  | i::rest => Comp.bind (copyRuntimeBlockValues block values rest) fun table =>
      Comp.bind (Comp.emit .arrayRead (block i)) fun B =>
      Comp.bind (Comp.emit .arrayRead (values B)) fun value =>
        Comp.emit .arrayWrite (Function.update table i value)

 theorem copyRuntimeBlockValues_val {n b : ℕ} (block : Fin n → Fin b) (values : Fin b → WithTop ℝ)
    (is : List (Fin n)) (i : Fin n) (hi : i∈is) :
    (copyRuntimeBlockValues block values is).val i=values (block i) := by
  induction is with
  | nil => cases hi
  | cons j rest ih =>
    simp only [copyRuntimeBlockValues,Comp.bind_val',Comp.emit_val]
    by_cases he : i=j
    · subst i; exact Function.update_self ..
    · rw [Function.update_of_ne he]
      exact ih ((List.mem_cons.mp hi).resolve_left he)

@[simp] theorem copyRuntimeBlockValues_cost {n b : ℕ} (block : Fin n → Fin b) (values : Fin b → WithTop ℝ)
    (is : List (Fin n)) : (copyRuntimeBlockValues block values is).cost=n+3*is.length := by
  induction is with
  | nil => simp [copyRuntimeBlockValues,Comp.emitN_cost]
  | cons i rest ih => simp [copyRuntimeBlockValues,Comp.bind_cost',Comp.emit_cost,ih]; omega

variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)
  (partition : RuntimeBlockPartition P index)
  (physical : Fin n → Fin G.n) (hphysical : ∀i,physical i=P.statePhys (index.symm i))
  (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)

structure RuntimeBaseValues where
  incoming : Fin n → WithTop ℝ
  outgoing : Fin n → WithTop ℝ
  base : Fin n → WithTop ℝ
  incoming_eq : ∀z,incoming (index z)=I_0 P z
  outgoing_eq : ∀z,outgoing (index z)=O_0 P z
  base_eq : ∀z,base (index z)=B_0 P z

noncomputable def buildRuntimeBaseValues : Comp (RuntimeBaseValues P index) := by
  let incoming := buildRuntimeIncomingValues P index partition arcs ha
  let outgoing := buildRuntimeOutgoingValues P index partition physical arcs ha
  let incomingState := copyRuntimeBlockValues partition.stateBlock incoming.val (List.finRange n)
  let outgoingState := copyRuntimeBlockValues partition.stateBlock outgoing.val (List.finRange n)
  let base := buildCertifiedMaxTable incomingState.val outgoingState.val
  have hi : ∀z,incomingState.val (index z)=I_0 P z := by
    intro z
    rw [copyRuntimeBlockValues_val _ _ _ _ (List.mem_finRange _)]
    exact buildRuntimeIncomingValues_correct P index partition arcs ha z
  have ho : ∀z,outgoingState.val (index z)=O_0 P z := by
    intro z
    rw [copyRuntimeBlockValues_val _ _ _ _ (List.mem_finRange _)]
    exact buildRuntimeOutgoingValues_correct P index partition physical hphysical arcs ha z
  let output : RuntimeBaseValues P index := {
    incoming := incomingState.val
    outgoing := outgoingState.val
    base := base.val.val
    incoming_eq := hi
    outgoing_eq := ho
    base_eq := by intro z; rw [base.val.property,hi,ho]; rfl
  }
  exact ⟨output,incoming.trace++outgoing.trace++incomingState.trace++outgoingState.trace++base.trace⟩

 theorem buildRuntimeBaseValues_cost :
    (buildRuntimeBaseValues P index partition physical hphysical arcs ha).cost ≤
      18*partition.size+42*arcs.length+G.n+32*n+56*G.m+5 := by
  have hi := buildRuntimeIncomingValues_cost P index partition arcs ha
  have ho := buildRuntimeOutgoingValues_cost P index partition physical arcs ha
  simp only [buildRuntimeBaseValues,Comp.cost,List.length_append]
  change (buildRuntimeIncomingValues P index partition arcs ha).cost+
    (buildRuntimeOutgoingValues P index partition physical arcs ha).cost+
    (copyRuntimeBlockValues partition.stateBlock _ (List.finRange n)).cost+
    (copyRuntimeBlockValues partition.stateBlock _ (List.finRange n)).cost+
    (buildCertifiedMaxTable _ _).cost ≤ _
  rw [copyRuntimeBlockValues_cost,copyRuntimeBlockValues_cost,buildCertifiedMaxTable_cost,List.length_finRange]
  omega

end SSSP.Local
