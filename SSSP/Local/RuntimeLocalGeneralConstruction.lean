import SSSP.Local.RuntimeLocalGeneralRetained

/-! Public general-local constructor. The selected original and reduced MST
streams and the executed owner arrays feed the complete forest and hierarchy. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

noncomputable def constructRuntimeLocalGeneral (G : PosGraph) (hlarge : 2*(L G.n)^4<G.n) :
    Comp (LocalHierarchyResult G) :=constructRuntimeLocalGeneralRetained G hlarge

theorem constructRuntimeLocalGeneral_cost (G : PosGraph) (hlarge : 2*(L G.n)^4<G.n) :
    ((constructRuntimeLocalGeneral G hlarge).cost : ℝ)≤
      1500000*((G.m : ℝ)+(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4)))) :=
  constructRuntimeLocalGeneralRetained_cost G hlarge
end SSSP.Local
