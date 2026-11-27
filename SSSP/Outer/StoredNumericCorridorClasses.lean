import SSSP.Outer.StoredNumericPaperPreparation
import SSSP.Outer.OuterCorridorClasses

/-! Corridor classification reads physical edge/owner arrays and searches the
retained numeric support grid. The paper view supplies only erased coverage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base)

noncomputable def buildStoredNumericCorridorClasses (edges : List (Fin G.m))
    (he : ∀e∈edges,e∈D.cutEdges) :
    Comp (List (ClassifiedJoinRecord grid.result.support.grid (prep.special.size+G.n))) :=
  buildOuterCorridorClasses grid.paperPreparation prep.special.size edges he

 theorem buildStoredNumericCorridorClasses_originals (edges : List (Fin G.m))
    (he : ∀e∈edges,e∈D.cutEdges) :
    (buildStoredNumericCorridorClasses grid edges he).val.map ClassifiedJoinRecord.original=
      edges.map (outerCorridorRecord (D:=D) prep.special.size) :=
  buildOuterCorridorClasses_originals grid.paperPreparation prep.special.size edges he

 theorem buildStoredNumericCorridorClasses_cost (edges : List (Fin G.m))
    (he : ∀e∈edges,e∈D.cutEdges) :
    (buildStoredNumericCorridorClasses grid edges he).cost≤
      (35+32*(Nat.clog 2 (grid.result.support.grid.len+2)+1))*edges.length :=
  buildOuterCorridorClasses_cost grid.paperPreparation prep.special.size edges he

end SSSP.Outer
