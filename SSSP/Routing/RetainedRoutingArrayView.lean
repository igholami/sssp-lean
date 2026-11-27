import SSSP.Primitives.RetainedScalarArray

/-! Erased length-index transport of an actually allocated current scalar
column. The span and cells are unchanged; this introduces no storage. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingArrayView {capacity n m : ℕ} {α : Type}
    (table : RetainedScalarArray capacity α n) (equal : n=m) : RetainedScalarArray capacity α m where
  span:=table.span
  span_length_eq:=table.span_length_eq.trans equal
  cells:=table.cells
  size_eq:=table.size_eq.trans equal
  scalar:=table.scalar
  initialized:=by cases equal;exact table.initialized

 theorem routingArrayView_span {capacity n m : ℕ} {α : Type}
    (table : RetainedScalarArray capacity α n) (equal : n=m) : (routingArrayView table equal).span=table.span :=rfl

 theorem routingArrayView_owned {capacity n m : ℕ} {α : Type} {live : List (ScalarSpan capacity)}
    (table : RetainedScalarArray capacity α n) (equal : n=m) (owned : ScalarArrayOwnership live table) :
    ScalarArrayOwnership live (routingArrayView table equal) :=owned

end SSSP.Routing
