import SSSP.Local.StoredLocalRadialCost
import SSSP.Local.StoredPivotKeyCount

/-! The actual factor-one name index satisfies the same linear preprocessing
bound as the retained radial index. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem OwnerDecomp.pivotBottleneckWork_factor_mono (vertices pivots : ℕ) :
    Monotone (pivotBottleneckWork vertices pivots) := by
  intro a b hab
  have hlog : Nat.log 2 a≤ Nat.log 2 b := Nat.log_mono_right hab
  unfold pivotBottleneckWork
  gcongr

theorem buildRuntimeNameIndex_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
    (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
    (hlarge : 2*(L G.n)^4< G.n) :
    (buildOwnerStoredBottleneck data howner hpivots 1).cost≤100000*G.n := by
  have hc := OwnerDecomp.buildStoredPivotBottleneck_cost data.decomp data.assignment.corridors
    data.pivotVertices data.pivotVertices_nodup hpivots data.assignment.owner howner
    (by intro v;rw [howner];exact (data.pivotVertices_mem _).mpr (data.decomp.owner_mem_A v)) 1
  change (buildOwnerStoredBottleneck data howner hpivots 1).cost≤
    OwnerDecomp.pivotBottleneckWork G.n data.pivotVertices.length 1 at hc
  have hs : data.pivotVertices.toFinset=data.decomp.A := by
    ext v
    simpa only [List.mem_toFinset] using data.pivotVertices_mem v
  have hcount : data.pivotVertices.length=data.decomp.A.card := by
    rw [←hs,List.toFinset_card_of_nodup data.pivotVertices_nodup]
  have hn : 1≤ data.pivotVertices.length := by
    have hv := data.decomp.owner_mem_A (reducedGraph G T).defaultRoot
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem ((data.pivotVertices_mem _).mpr hv))
  have hAN : data.pivotVertices.length≤ G.n := by
    change data.pivotVertices.length≤(reducedGraph G T).n
    exact data.pivotVertices_nodup.length_le_card.trans_eq (Fintype.card_fin _)
  have hcard : data.pivotVertices.length≤2*(1+G.n/(L G.n)^4) := by
    rw [hcount]
    exact data.decomp.A_card_le
  exact hc.trans ((OwnerDecomp.pivotBottleneckWork_factor_mono G.n data.pivotVertices.length G.n_pos).trans
    (OwnerDecomp.pivotBottleneckWork_local_linear G.n data.pivotVertices.length G.n_pos hn hAN hcard hlarge))
end SSSP.Local
