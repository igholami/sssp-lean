import SSSP.Local.StoredPivotBottleneckCost
import SSSP.Local.StoredLocalRadialConstruction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem OwnerDecomp.buildStoredPivotBottleneck_key_count {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (D : OwnerDecomp G T b) (corridors : OwnerCorridorData G T b)
    (pivots : List (Fin G.n)) (hn : pivots.Nodup)
    (hpivots : ∀v,v∈pivots ↔v∈pivotSetA G T b)
    (owner : Fin G.n →Fin G.n) (howner : ∀v,owner v=D.owner v)
    (howner_mem : ∀v,owner v∈pivots) (factor : ℕ) :
    (OwnerDecomp.buildStoredPivotBottleneck D corridors pivots hn hpivots owner howner howner_mem factor).val.size ≤
      2*pivots.length := by
  have hp : (packVertices pivots hn).val.inverse.size=pivots.length :=by
    simpa only [Array.length_toList] using congrArg List.length (packVertices pivots hn).val.inverse_eq
  have he:=OwnerDecomp.collectPivotCorridors_length corridors pivots
  unfold OwnerDecomp.buildStoredPivotBottleneck
  simp only [buildStoredRecordBottleneck_size,OwnerDecomp.copyPackedPivotCorridors_length]
  change (packVertices pivots hn).val.inverse.size+(OwnerDecomp.collectPivotCorridors corridors pivots).val.length ≤ _
  omega

theorem buildOwnerStoredBottleneck_key_count {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerConstructionData G T b)
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA G T b) (factor : ℕ) :
    (buildOwnerStoredBottleneck data howner hpivots factor).val.size ≤ 2*data.pivotVertices.length :=
  OwnerDecomp.buildStoredPivotBottleneck_key_count _ _ _ _ _ _ _ _ _

end SSSP.Local
