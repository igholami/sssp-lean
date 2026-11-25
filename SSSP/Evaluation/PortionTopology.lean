import SSSP.Evaluation.SlotPotential

set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- A tight crossing whose predecessor and successor lie in one visit portion
is a light arc. The half-open upper endpoint gives the strict inequality. -/
theorem portion_crossing_light {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (X : Fin ONH.K)
    (e : Fin D.M) (u v a b : ℝ)
    (hu : u ≤ a) (hb : b < v) (hab : b = a + D.len e)
    (hwidth : v - u ≤ ONH.nu X) : D.len e < ONH.nu X := by
  linarith

/-- Within one visit portion, a tight interchild entrance comes from an earlier
child. This is the rank step of the protected-prefix induction. -/
theorem portion_crossing_forward {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {X c1 c2 : Fin ONH.K}
    (hXI : ONH.isInternal X = true)
    (hp1 : ONH.forest.parent c1 = some X) (hp2 : ONH.forest.parent c2 = some X)
    (hne : c1 ≠ c2) (e : Fin D.M)
    (hsrc : ONH.forest.IsAncestor c1 (ONH.leaf (D.src e)))
    (hdst : ONH.forest.IsAncestor c2 (ONH.leaf (D.dst e)))
    (u v a b : ℝ) (hu : u ≤ a) (hb : b < v)
    (hab : b = a + D.len e) (hwidth : v - u ≤ ONH.nu X) :
    (ONH.childOrder X).idxOf c1 < (ONH.childOrder X).idxOf c2 := by
  exact ONH.childOrder_topo X c1 c2 e hXI hp1 hp2 hne hsrc hdst
    (portion_crossing_light ONH X e u v a b hu hb hab hwidth)

/-- Every state below an internal node belongs to one of its ordered children. -/
theorem child_below_of_internal {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) {X : Fin ONH.K}
    (hXI : ONH.isInternal X = true) {x : Fin D.N}
    (hx : ONH.forest.IsAncestor X (ONH.leaf x)) :
    ∃ c, ONH.forest.parent c = some X ∧ ONH.forest.IsAncestor c (ONH.leaf x) := by
  have hd := childOrder_length_ge_two ONH hXI
  have hpos : 0 < (ONH.childOrder X).length := by omega
  have hb := ONH.leafInterval_children X hXI hpos
  have hmem := (ONH.leafInterval_mem X x).mp hx
  have hr : runLeafLo ONH X 0 ≤ (ONH.leafPos x).val ∧
      (ONH.leafPos x).val < runLeafHi ONH X ((ONH.childOrder X).length - 1) := by
    simp only [runLeafLo, runLeafHi, hpos,
      show (ONH.childOrder X).length - 1 < (ONH.childOrder X).length by omega, ↓reduceDIte]
    rw [← hb.1, ← hb.2.1]
    exact hmem
  obtain ⟨t, ht, _, _, hchild⟩ :=
    ((runLeaf_spec ONH hXI (lo := 0) (hi := (ONH.childOrder X).length - 1)
      (by omega) (by omega)).2.2 x).mp hr
  exact ⟨(ONH.childOrder X)[t]'ht,
    (ONH.childOrder_mem X _).mp (List.getElem_mem ht), hchild⟩

end SSSP.Evaluation
