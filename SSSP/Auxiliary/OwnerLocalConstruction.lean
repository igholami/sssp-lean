import SSSP.Auxiliary.OwnerDistances
import SSSP.Evaluation.NormalizationPreservation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

def NormalizedLocalBounds {phys : Multigraph} {graph : StateGraph phys}
    (NH : NormalizedHierarchy graph) (cutoff : ℝ) : Prop :=
  (∃ root : Fin NH.K, root ∈ NH.rootOrder ∧ ∀ x, NH.forest.IsAncestor root (NH.leaf x)) ∧
    (∀ c, NH.isInternal c = true → NH.nu c ≤ cutoff)

theorem atomLocalBundle_N_pos (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
    (hr : r ≠ auxRoot D cert) (bundle : AtomLocalBundle D cert hmst r hr) : 1 ≤ bundle.cap.D.N := by
  have h := (bundle.cap.nativeEntry ⟨0,(atomReplaceable D cert hmst r hr).graph.n_pos⟩).isLt
  omega

theorem cappedOrderedLocal_properties {phys : Multigraph} {cutoff : ℝ}
    {atom : ReplaceableAtom phys cutoff} (cap : CappedAtomHierarchy atom) :
    let nh := (normalizeHierarchy cap.H cap.isAnc_root).val
    let onh := (orderChildren nh).val
    NormalizedLocalBounds onh.toNormalizedHierarchy cutoff ∧ onh.c0 = 2 := by
  let nh := (normalizeHierarchy cap.H cap.isAnc_root).val
  let onh := (orderChildren nh).val
  have hs : NormalizedLocalBounds nh cutoff :=
    normalizeHierarchy_single_root_and_units cap.H cap.isAnc_root cap.singleRoot cap.singleRoot_isRoot
      cap.all_rootOf_eq cutoff cap.height_le_c
  have hview : onh.toNormalizedHierarchy = nh := orderChildren_hierarchy nh
  have hreturned : NormalizedLocalBounds onh.toNormalizedHierarchy cutoff := hview.symm ▸ hs
  have hc : onh.c0 = 2 := (orderChildren_c0 nh).trans
    ((normalizeHierarchy_c0 cap.H cap.isAnc_root).trans cap.c0_eq)
  exact ⟨hreturned,hc⟩

attribute [local irreducible] normalizeHierarchyStoredTwo orderChildrenStored
  normalizeHierarchy orderChildren constructLocalWithStoredSmall capLocalHierarchy

theorem buildAtomLocal_properties (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
    (hr : r ≠ auxRoot D cert) :
    let bundle := (buildAtomLocal D cert hmst r hr).val
    NormalizedLocalBounds bundle.onh.toNormalizedHierarchy (qVal D cert r) ∧ bundle.onh.c0 = 2 := by
  let cap := (capLocalHierarchy (atomReplaceable D cert hmst r hr)
    (constructLocalWithStoredSmall (atomReplaceable D cert hmst r hr).graph).val).val
  change NormalizedLocalBounds
    (orderChildrenStored (normalizeHierarchyStoredTwo cap.H cap.isAnc_root cap.c0_eq).val).val.toNormalizedHierarchy
      (qVal D cert r) ∧
    (orderChildrenStored (normalizeHierarchyStoredTwo cap.H cap.isAnc_root cap.c0_eq).val).val.c0 = 2
  rw [orderChildrenStored_val, normalizeHierarchyStoredTwo_val]
  exact cappedOrderedLocal_properties cap

theorem buildOwnerAtomBundlesList_provenance (hmst : T.IsMST)
    (xs : List {r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert}) :
    ∀ entry ∈ (buildOwnerAtomBundlesList D cert hmst xs).val,
      entry.2 = (buildAtomLocal D cert hmst entry.1.1 entry.1.2).val := by
  induction xs with
  | nil => simp [buildOwnerAtomBundlesList]
  | cons p xs ih =>
    intro entry he
    change entry ∈ (⟨p,(buildAtomLocal D cert hmst p.1 p.2).val⟩ ::
      (buildOwnerAtomBundlesList D cert hmst xs).val) at he
    rcases List.mem_cons.mp he with heq | he
    · subst entry
      rfl
    · exact ih entry he

end SSSP.Auxiliary
