import SSSP.Local.RuntimeNamedSupportPrelude
import SSSP.Local.GridWidthBounds
import SSSP.Local.StoredPivotKeyCount

/-! Sizes of the actual retained support list and grid, used to aggregate the
implemented preparation cost. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

theorem RuntimeNamedSupportPrelude.supports_length_le (p : RuntimeNamedSupportPrelude G T data computed) :
    p.supports.length≤ p.index.size := by
  have h := congrArg List.length p.support_names
  simp only [List.length_map] at h
  exact h.trans_le ((List.length_filter_le _ _).trans_eq (by simp only [List.length_finRange]))

theorem uniformWidthGrid_length_bound (width : ℕ) (xs : List (ℝ×ℝ))
    (hpos : ∀p∈xs,0< p.1 ∧p.1≤ p.2) (hw : ∀p∈xs,p.2≤ p.1*(2:ℝ)^width) :
    (buildUniformWidthGrid width xs hpos hw).val.val.len≤(width+1)*xs.length := by
  let sorted := (SSSP.Routing.mergeSortComp Prod.fst xs).val
  have hperm := SSSP.Routing.mergeSortComp_perm Prod.fst xs
  have hp : ∀p∈sorted,0< p.1 ∧p.1≤ p.2 := fun p hp => hpos p (hperm.mem_iff.mp hp)
  have hwidth : ∀p∈sorted,p.2≤ p.1*(2:ℝ)^width := fun p hp => hw p (hperm.mem_iff.mp hp)
  have h := componentGridPoints_length_uniform width ((width+1)*xs.length) sorted hp hwidth
  rw [hperm.length_eq,←mergeIntervalsTraced_val] at h
  exact h

theorem buildStoredNamedSupportFrameGrid_len (supports : Array (ℝ×ℝ)) (width : ℕ)
    (hpos : ∀p∈supports.toList,0< p.1 ∧p.1≤ p.2)
    (hw : ∀p∈supports.toList,p.2≤ p.1*(2:ℝ)^width) :
    (buildStoredNamedSupportFrameGrid supports width hpos hw).val.grid.len≤(width+1)*supports.size := by
  change (buildUniformWidthGrid width supports.toList hpos hw).val.val.len≤ _
  simpa only [Array.length_toList] using uniformWidthGrid_length_bound width supports.toList hpos hw

variable (data)
  (howner : ∀v,data.assignment.owner v=data.decomp.owner v)
  (hpivots : ∀v,v∈data.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (cache : StoredRadialTableCache (localRadialParams G T data.decomp)) (computed)

theorem buildRuntimeNamedSupportPrelude_grid_len :
    let out := (buildRuntimeNamedSupportPrelude data howner hpivots cache computed).val
    out.grid.grid.len≤(26*L G.n+1)*out.index.size := by
  let out := (buildRuntimeNamedSupportPrelude data howner hpivots cache computed).val
  have hs := out.supports_length_le
  have hg : out.grid.grid.len≤(26*L G.n+1)*out.supports.length := by
    dsimp only [out,buildRuntimeNamedSupportPrelude]
    apply (buildStoredNamedSupportFrameGrid_len _ _ _ _).trans
    rw [NamedSupportCatalogue.support_size]
  exact hg.trans (Nat.mul_le_mul_left _ hs)

theorem buildRuntimeNamedSupportPrelude_key_count :
    (buildRuntimeNamedSupportPrelude data howner hpivots cache computed).val.index.size≤2*data.pivotVertices.length :=
  buildOwnerStoredBottleneck_key_count data howner hpivots 1
end SSSP.Local
