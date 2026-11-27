import SSSP.Evaluation.LoggedScanRefinement

/-! The paper's slot traversal composes child costs without multiplying a
constant at each depth. Every terminating traversal includes its status write. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {ONH : OrderedNormalizedHierarchy D} {hN : 1≤D.N}

private theorem loggedSlotWrite_refines (value : LoggedState ONH hN) :
    Comp.RefinesWith 8 (fun _ =>3) (Comp.emit .arrayWrite value) (Comp.emit .arrayWrite value) :=
  ⟨rfl,by change 1+3≤8*1;decide⟩

theorem visitSlotsLogged_refines_with (aux : EvalAux ONH)
    (actual reference : Fin ONH.K→ℝ→ℝ→ WithTop ℝ→ Option ℝ→ LoggedState ONH hN→ Comp (LoggedState ONH hN))
    (hchild : ∀c u v cap parent st,Comp.Refines 8 (actual c u v cap parent st) (reference c u v cap parent st))
    (X : Fin ONH.K) (u v : ℝ) (cap : WithTop ℝ) :
    ∀fuel lo expiry pieces st,Comp.RefinesWith 8 (fun _ =>3)
      (visitSlotsLogged aux actual X u v cap fuel lo expiry pieces st)
      (visitSlotsLogged aux reference X u v cap fuel lo expiry pieces st) := by
  intro fuel
  induction fuel with
  | zero =>intro lo expiry pieces st;exact loggedSlotWrite_refines _
  | succ fuel ih =>
    intro lo expiry pieces st
    cases pieces with
    | nil =>exact loggedSlotWrite_refines _
    | cons first rest =>
      rw [visitSlotsLogged,visitSlotsLogged]
      apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
      intro ltV
      apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
      intro leCap
      split_ifs with hgo
      · apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro b
        apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro lower
        apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro upper
        apply Comp.RefinesWith.bind (scanZipperLogged_refines 8 (by decide) aux actual reference hchild X b lower upper cap _ [] (first::rest) st)
        intro result
        apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
        intro alive
        cases result.1 with
        | nil =>exact loggedSlotWrite_refines _
        | cons head tail =>
          split_ifs with hret
          · exact loggedSlotWrite_refines _
          · apply Comp.RefinesWith.bind (Comp.Refines.refl _ (by decide))
            intro advance
            split_ifs with hadvance
            · exact ih _ _ _ _
            · exact loggedSlotWrite_refines _
      · exact loggedSlotWrite_refines _
end SSSP.Evaluation
