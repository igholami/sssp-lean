import SSSP.Local.SubstitutionAssembly
import SSSP.Local.StoredLocalAlgorithm
import SSSP.Primitives.DependentTableValues

/-! Retain and consume capped atom results, rather than running a Unit-valued
cost pass and independently reconstructing its answers. The local algorithm is
an explicit parameter; the stored instance uses materialized reduction and the
computed large-case hierarchy. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def buildAtomCapTableUsing {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D)
    (buildLocal : (G : PosGraph) → Comp (LocalHierarchyResult G)) :
    Comp ((p : Fin PH.numParts) → (hp : PH.isAtom p = true) → CappedAtomHierarchy (PH.atom p hp)) :=
  buildDependentTable fun p =>
    if hp : PH.isAtom p = true then
      Comp.bind (buildLocal (PH.atom p hp).graph) fun result =>
      Comp.bind (capLocalHierarchy (PH.atom p hp) result) fun capped =>
        Comp.pure (fun _ => capped)
    else Comp.pure (fun h => False.elim (hp h))

@[simp] theorem buildAtomCapTableUsing_val {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (buildLocal : (G : PosGraph) → Comp (LocalHierarchyResult G))
    (p : Fin PH.numParts) (hp : PH.isAtom p = true) :
    (buildAtomCapTableUsing PH buildLocal).val p hp =
      (capLocalHierarchy (PH.atom p hp) (buildLocal (PH.atom p hp).graph).val).val := by
  simp [buildAtomCapTableUsing, hp, Comp.bind_val']

theorem buildAtomCapTableUsing_cost {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (buildLocal : (G : PosGraph) → Comp (LocalHierarchyResult G)) :
    (buildAtomCapTableUsing PH buildLocal).cost = 2 * PH.numParts +
      ((List.finRange PH.numParts).filterMap (fun p =>
        if hp : PH.isAtom p = true then some (⟨p, hp⟩ : {p // PH.isAtom p = true}) else none) |>.map
        (fun ap => (buildLocal (PH.atom ap.1 ap.2).graph).cost +
          (capLocalHierarchy (PH.atom ap.1 ap.2) (buildLocal (PH.atom ap.1 ap.2).graph).val).cost)).sum := by
  unfold buildAtomCapTableUsing
  rw [buildDependentTable_cost]
  congr 1
  generalize List.finRange PH.numParts = parts
  induction parts with
  | nil => rfl
  | cons p rest ih =>
    by_cases hp : PH.isAtom p = true <;>
      simp [hp, Comp.bind_cost', ih]

noncomputable def substituteAtomsUsing {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D)
    (buildLocal : (G : PosGraph) → Comp (LocalHierarchyResult G)) : Comp (SubstitutedHierarchy PH) :=
  Comp.bind (buildAtomCapTableUsing PH buildLocal) fun capped =>
    (assembleSubstitution PH capped).val

noncomputable def substituteAtomsStored {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) : Comp (SubstitutedHierarchy PH) :=
  substituteAtomsUsing PH constructLocalStored

theorem substituteAtomsUsing_cost {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (buildLocal : (G : PosGraph) → Comp (LocalHierarchyResult G)) :
    (substituteAtomsUsing PH buildLocal).cost = (buildAtomCapTableUsing PH buildLocal).cost +
      (assembleSubstitution PH (buildAtomCapTableUsing PH buildLocal).val).val.cost :=
  Comp.bind_cost' _ _

theorem substituteAtomsUsing_cost_eq {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (buildLocal : (G : PosGraph) → Comp (LocalHierarchyResult G)) :
    (substituteAtomsUsing PH buildLocal).cost = 2 * PH.numParts +
      ((List.finRange PH.numParts).filterMap (fun p =>
        if hp : PH.isAtom p = true then some (⟨p, hp⟩ : {p // PH.isAtom p = true}) else none) |>.map
        (fun ap => (buildLocal (PH.atom ap.1 ap.2).graph).cost +
          (capLocalHierarchy (PH.atom ap.1 ap.2) (buildLocal (PH.atom ap.1 ap.2).graph).val).cost)).sum +
      (assembleSubstitution PH (fun p hp =>
        (capLocalHierarchy (PH.atom p hp) (buildLocal (PH.atom p hp).graph).val).val)).val.cost := by
  have hc : (buildAtomCapTableUsing PH buildLocal).val = fun p hp =>
      (capLocalHierarchy (PH.atom p hp) (buildLocal (PH.atom p hp).graph).val).val := by
    funext p hp
    exact buildAtomCapTableUsing_val PH buildLocal p hp
  rw [substituteAtomsUsing_cost, buildAtomCapTableUsing_cost, hc]

end SSSP.Local
