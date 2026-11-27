import SSSP.Local.LocalHierarchy
import SSSP.Local.StoredLocalSmallCost
import SSSP.Local.StoredLocalSmallProperties

/-! Compatibility adapter for the fully implemented public local construction. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def constructLocalWithStoredSmall (G : PosGraph) : Comp (LocalHierarchyResult G) :=constructLocal G

theorem constructLocalWithStoredSmall_cost_le (G : PosGraph) :
    ((constructLocalWithStoredSmall G).cost : ℝ)≤
      C_loc*((G.m : ℝ)+(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4)))) :=
  constructLocal_cost_le G

end SSSP.Local
