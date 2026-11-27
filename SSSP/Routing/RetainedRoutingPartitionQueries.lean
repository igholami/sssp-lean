import SSSP.Routing.RetainedRoutingPartition

/-! Constant-cost connectivity queries use the materialized component column.
Their exact graph meaning follows from the erased union invariant. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RetainedRoutingPartition
variable {capacity r count : ℕ} {readEdge : Fin count→Comp (Fin r×Fin r)}
  {before : ScalarArena capacity} {live : List (ScalarSpan capacity)}

 def sameComponent (partition : RetainedRoutingPartition readEdge before live) (u v : Fin r) : Comp Bool :=
  let a:=readRetainedScalar partition.current.comp partition.current.compOwned u
  let b:=readRetainedScalar partition.current.comp partition.current.compOwned v
  let compared:=Comp.wordEq a.val.val b.val.val
  ⟨compared.val,a.trace++b.trace++compared.trace⟩

 theorem sameComponent_cost (partition : RetainedRoutingPartition readEdge before live) (u v : Fin r) :
    (partition.sameComponent u v).cost=9 :=by
  unfold sameComponent
  simp only [Comp.cost,List.length_append]
  change (readRetainedScalar partition.current.comp partition.current.compOwned u).cost+
    (readRetainedScalar partition.current.comp partition.current.compOwned v).cost+
    (Comp.wordEq _ _).cost=9
  rw [readRetainedScalar_cost,readRetainedScalar_cost,Comp.wordEq_cost]

 theorem sameComponent_correct (partition : RetainedRoutingPartition readEdge before live) (u v : Fin r) :
    (partition.sameComponent u v).val=true ↔
      SubReachable (routingUFPassEdges readEdge count 0 (by omega) ∅) u v :=by
  obtain ⟨reference,inv,typed,same⟩:=partition.correct
  unfold sameComponent
  simp only [Comp.wordEq_val,decide_eq_true_eq,Fin.val_inj,readRetainedScalar_val]
  have uvalue : partition.current.comp.cells[u.val]'(by rw [partition.current.comp.size_eq];exact u.isLt)=reference.comp u :=by
    rw [←same]
    exact typed.comp_eq u
  have vvalue : partition.current.comp.cells[v.val]'(by rw [partition.current.comp.size_eq];exact v.isLt)=reference.comp v :=by
    rw [←same]
    exact typed.comp_eq v
  rw [uvalue,vvalue]
  exact inv.equiv_reach u v

end RetainedRoutingPartition
end SSSP.Routing
