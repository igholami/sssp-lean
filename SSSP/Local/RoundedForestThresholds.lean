import SSSP.Local.RoundedForestHeights

/-! Threshold guarantees for the actual grid-base height array. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem roundedForestHeight_approx {n : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords source.source.records).val.length)) :
    roundedForestHeight source hn u≤source.source.merges.height u ∧
      source.source.merges.height u≤2*roundedForestHeight source hn u := by
  by_cases hp : 0<source.source.merges.height u
  · have hb := roundedForestHeight_bounds source hn u hp
    exact ⟨hb.2.1,le_of_lt hb.2.2⟩
  · have hz : source.source.merges.height u=0 := le_antisymm (not_lt.mp hp) (hn u)
    rw [roundedForestHeight_zero source hn u hz,hz]
    constructor <;> norm_num

 theorem roundedForestThreshold_forward {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (leaf : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (u v : Fin states) (W : ℝ)
    (h : forestBottleneckValue source.source.forest source.source.merges.height leaf u v≤(W:WithTop ℝ)) :
    forestBottleneckValue source.source.forest (roundedForestHeight source hn) leaf u v≤(W:WithTop ℝ) := by
  unfold forestBottleneckValue at h ⊢
  cases he : source.source.forest.lca (leaf u) (leaf v) with
  | none => simpa only [he] using h
  | some a =>
    simp only [he,WithTop.coe_le_coe] at h ⊢
    exact (roundedForestHeight_approx source hn a).1.trans h

 theorem roundedForestThreshold_backward {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (leaf : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (u v : Fin states) (W : ℝ)
    (h : forestBottleneckValue source.source.forest (roundedForestHeight source hn) leaf u v≤(W:WithTop ℝ)) :
    forestBottleneckValue source.source.forest source.source.merges.height leaf u v≤((2*W:ℝ):WithTop ℝ) := by
  unfold forestBottleneckValue at h ⊢
  cases he : source.source.forest.lca (leaf u) (leaf v) with
  | none =>
    simp [he] at h
  | some a =>
    simp only [he,WithTop.coe_le_coe] at h ⊢
    exact (roundedForestHeight_approx source hn a).2.trans (by linarith)

end SSSP.Local
