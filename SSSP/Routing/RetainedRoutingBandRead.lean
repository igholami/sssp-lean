import SSSP.Routing.RetainedRoutingBands

/-! Actual scalar getters for fully processed bands and the used anchor prefix. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingBandsResult
variable {capacity n : ℕ} {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

 def readAssigned (data : RoutingBandsResult n before live) (i : Fin n) : Comp ℕ :=
  readRetainedScalar data.current.assigned data.current.assignedOwned i

 theorem readAssigned_cost (data : RoutingBandsResult n before live) (i : Fin n) :
    (data.readAssigned i).cost=4 :=readRetainedScalar_cost _ _ _

 def readAnchor (data : RoutingBandsResult n before live) (i : Fin data.current.used) : Comp ℝ :=
  readRetainedScalar data.current.anchors data.current.anchorsOwned
    ⟨i.val,lt_of_lt_of_le i.isLt (data.current.used_le.trans (le_of_eq data.processed_eq))⟩

 theorem readAnchor_cost (data : RoutingBandsResult n before live) (i : Fin data.current.used) :
    (data.readAnchor i).cost=4 :=readRetainedScalar_cost _ _ _

 theorem readAssigned_val (data : RoutingBandsResult n before live) (i : Fin n) :
    (data.readAssigned i).val=data.current.assigned.cells[i.val]'(by rw [data.current.assigned.size_eq];exact i.isLt) :=
  readRetainedScalar_val _ _ _

 theorem readAnchor_val (data : RoutingBandsResult n before live) (i : Fin data.current.used) :
    (data.readAnchor i).val=data.current.anchors.cells[i.val]'(by
      rw [data.current.anchors.size_eq]
      exact lt_of_lt_of_le i.isLt (data.current.used_le.trans (le_of_eq data.processed_eq))) :=
  readRetainedScalar_val _ _ _

end RoutingBandsResult
end SSSP.Routing
