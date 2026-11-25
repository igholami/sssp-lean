import SSSP.Evaluation.SlotPotential
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- A nonretroactive outside decrease preserves the current clean frontier. -/
theorem decreaseLeaf_cleanBefore {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    {cuts : Finset ℕ} {st : EvalState ONH hN} {onStack : Fin ONH.K → Prop}
    (hs : StructInv ONH cuts st onStack) (X : Fin ONH.K) (t : ℝ)
    (hc : CleanBefore st X t) (y : Fin D.N) (value : ℝ) (hv : t ≤ value) :
    CleanBefore (decreaseLeaf y (value : WithTop ℝ) st).val X t := by
  have hp := postExtOffers_spec [(y,value)] cuts st onStack hs
  have hclean : CleanBefore (postExtOffers [(y,value)] st).val X t := by
    intro x hact
    have hact0 : ActiveUnder st X x :=
      ⟨hact.1, fun w h1 h2 => by rw [← hp.2.2.1]; exact hact.2 w h1 h2⟩
    exact hp.2.2.2.2.2.1 x t (hc x hact0) (by
      intro v hmem
      have heq := List.mem_singleton.mp hmem
      cases heq
      exact hv)
  simpa only [postExtOffers, Comp.bind_val', Comp.pure_val] using hclean

end SSSP.Evaluation
