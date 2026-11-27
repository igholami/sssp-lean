import SSSP.Local.ClassedJoinForestWitness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

theorem buildClassedJoinForest_positive_query_class {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (u v : Fin n) (H : ℝ) (hH : 0<H)
    (hvalue : ((buildClassedJoinForest source).val.index.query u v).val=(H : WithTop ℝ)) :
    ∃i : Fin grid.len,grid.base i=H := by
  let out := (buildClassedJoinForest source).val
  rw [KruskalMergeIndex.query_val] at hvalue
  cases hc : out.index.forest.lca (out.index.leaf u) (out.index.leaf v) with
  | none =>
    change forestBottleneckValue out.index.forest out.index.height out.index.leaf u v=_ at hvalue
    simp only [forestBottleneckValue,hc] at hvalue
    exact False.elim ((ne_of_lt (WithTop.coe_lt_top H)) hvalue.symm)
  | some C =>
    have hh : out.index.height C=H := by
      change forestBottleneckValue out.index.forest out.index.height out.index.leaf u v=_ at hvalue
      simp only [forestBottleneckValue,hc] at hvalue
      exact WithTop.coe_injective hvalue
    have hnonzero : out.index.height C≠0 := by rw [hh];exact ne_of_gt hH
    obtain ⟨e,he,hw,hne,hl⟩ := buildClassedJoinForest_nonzero_event_witness source C hnonzero
    exact ⟨e.classID,e.lower_eq.symm.trans (hw.trans hh)⟩

end SSSP.Local
