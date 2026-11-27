import SSSP.Local.ClassedJoinForestQueryClass
import SSSP.Local.ClassedJoinForestStrict
import SSSP.Local.ClassedJoinForestConnectivity

/-! A classed query is determined by full connectivity and the strict tests at
its retained grid bases. This permits correctness transport between actual MST
streams without equating their edge lists or reconstruction shapes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem buildClassedJoinForest_query_cases {grid : DoublingGrid} {n : ℕ}
    (source : List (ClassifiedJoinRecord grid n)) (u v : Fin n) :
    let q := ((buildClassedJoinForest source).val.index.query u v).val
    q=⊤ ∨ q=0 ∨ ∃i : Fin grid.len,q=(grid.base i : WithTop ℝ) := by
  let out := (buildClassedJoinForest source).val
  change _
  rw [KruskalMergeIndex.query_val]
  cases hc : out.index.forest.lca (out.index.leaf u) (out.index.leaf v) with
  | none => exact Or.inl (by simp only [forestBottleneckValue,hc])
  | some C =>
    by_cases hz : out.index.height C=0
    · exact Or.inr (Or.inl (by change (out.index.height C : WithTop ℝ)=0;rw [hz];rfl))
    · obtain ⟨e,he,hw,hne,hl⟩ := buildClassedJoinForest_nonzero_event_witness source C hz
      refine Or.inr (Or.inr ⟨e.classID,?_⟩)
      simp only [forestBottleneckValue,hc]
      exact congrArg (fun r : ℝ =>(r : WithTop ℝ)) (hw.symm.trans e.lower_eq)

 theorem withTopGridValues_eq (grid : DoublingGrid) (a b : WithTop ℝ)
    (ha : a=⊤ ∨ a=0 ∨ ∃i : Fin grid.len,a=(grid.base i : WithTop ℝ))
    (hb : b=⊤ ∨ b=0 ∨ ∃i : Fin grid.len,b=(grid.base i : WithTop ℝ))
    (htop : a=⊤ ↔ b=⊤)
    (hboundary : ∀i : Fin grid.len,a<(grid.base i : WithTop ℝ) ↔ b<(grid.base i : WithTop ℝ)) : a=b := by
  have nonnegative : ∀q : WithTop ℝ,(q=⊤ ∨ q=0 ∨ ∃i : Fin grid.len,q=(grid.base i : WithTop ℝ)) → 0≤q := by
    intro q hq
    rcases hq with rfl|rfl|⟨i,rfl⟩
    · exact le_top
    · exact le_refl _
    · exact_mod_cast (grid.base_pos i).le
  have no_lt : ∀a b : WithTop ℝ,
      (a=⊤ ∨ a=0 ∨ ∃i : Fin grid.len,a=(grid.base i : WithTop ℝ)) →
      (b=⊤ ∨ b=0 ∨ ∃i : Fin grid.len,b=(grid.base i : WithTop ℝ)) →
      (a=⊤ ↔ b=⊤) → (∀i,a<(grid.base i : WithTop ℝ) ↔ b<(grid.base i : WithTop ℝ)) → ¬a<b := by
    intro a b ha hb ht hi hlt
    rcases hb with htop|hz|⟨i,hbase⟩
    · have hat : a=⊤ := ht.mpr htop
      rw [hat,htop] at hlt
      exact (lt_irrefl _) hlt
    · rw [hz] at hlt
      exact (not_lt_of_ge (nonnegative a ha)) hlt
    · have hal : a<(grid.base i : WithTop ℝ) := by rw [←hbase];exact hlt
      have hbl := (hi i).mp hal
      rw [hbase] at hbl
      exact (lt_irrefl _) hbl
  exact le_antisymm (le_of_not_gt (no_lt b a hb ha htop.symm (fun i =>(hboundary i).symm)))
    (le_of_not_gt (no_lt a b ha hb htop hboundary))

 theorem buildClassedJoinForest_query_eq_of_boundaries {grid : DoublingGrid} {n m : ℕ}
    (left : List (ClassifiedJoinRecord grid n)) (right : List (ClassifiedJoinRecord grid m))
    (u v : Fin n) (a b : Fin m)
    (htop : ((buildClassedJoinForest left).val.index.query u v).val=⊤ ↔
      ((buildClassedJoinForest right).val.index.query a b).val=⊤)
    (hboundary : ∀i : Fin grid.len,
      Relation.EqvGen (strictThresholdRecordEdge (left.map ClassifiedJoinRecord.original) (grid.base i)) u v ↔
      Relation.EqvGen (strictThresholdRecordEdge (right.map ClassifiedJoinRecord.original) (grid.base i)) a b) :
    ((buildClassedJoinForest left).val.index.query u v).val=
      ((buildClassedJoinForest right).val.index.query a b).val := by
  apply withTopGridValues_eq grid _ _ (buildClassedJoinForest_query_cases left u v)
    (buildClassedJoinForest_query_cases right a b) htop
  intro i
  rw [buildClassedJoinForest_strict_boundary,buildClassedJoinForest_strict_boundary]
  exact hboundary i

end SSSP.Local
