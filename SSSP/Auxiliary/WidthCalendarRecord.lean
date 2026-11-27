import SSSP.Auxiliary.WidthCells
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Runtime record obtained from one occupied `(piece,width-index)` group.
The real width is a retained physical grid register, and the count is the
integer result of the maximum-index/subtraction/shift construction. -/
structure WidthCalendarRecord where
  piece : Fin (auxGraph D cert).n
  piece_mem : piece∈graphPieceReps D cert
  q : ℕ
  occupied : q∈occupiedWidths D cert piece
  width : ℝ
  width_eq : width=gridVal D cert piece q
  count : ℕ
  count_eq : count=cellCount D cert piece q
end SSSP.Auxiliary
