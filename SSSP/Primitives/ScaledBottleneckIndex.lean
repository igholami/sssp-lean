import SSSP.Primitives.IntegerRealScaling
import SSSP.Primitives.KruskalMergeQueries
import SSSP.Primitives.DependentTable

/-! Materialize integer-cubed merge heights once. Subsequent bottleneck queries
read one retained height; the numerical product is built by shifts and additions. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def buildScaledMergeHeight {n k : ℕ} (idx : KruskalMergeIndex n k)
    (factor : ℕ) (v : Fin k) : Comp {h : ℝ // h=(factor : ℝ)^3*idx.height v} := by
  let value := Comp.emit .arrayRead (idx.height v)
  let run := scaleRealByNatCube factor value.val
  exact {
    val := ⟨run.val, scaleRealByNatCube_val factor value.val⟩
    trace := value.trace ++ run.trace }

theorem buildScaledMergeHeight_cost {n k : ℕ} (idx : KruskalMergeIndex n k)
    (factor : ℕ) (v : Fin k) :
    (buildScaledMergeHeight idx factor v).cost≤30*(Nat.log 2 factor+1)+10 := by
  have h:=scaleRealByNatCube_cost factor (idx.height v)
  unfold buildScaledMergeHeight
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+(scaleRealByNatCube factor (idx.height v)).cost≤_
  omega

structure ScaledBottleneckIndex {n k : ℕ} (idx : KruskalMergeIndex n k) (factor : ℕ) where
  height : Fin k → ℝ
  exact : ∀v,height v=(factor : ℝ)^3*idx.height v

noncomputable def ScaledBottleneckIndex.index {n k : ℕ} {idx : KruskalMergeIndex n k}
    {factor : ℕ} (data : ScaledBottleneckIndex idx factor) : KruskalMergeIndex n k :=
  {idx with height :=data.height}

noncomputable def buildScaledBottleneckIndex {n k : ℕ} (idx : KruskalMergeIndex n k)
    (factor : ℕ) : Comp (ScaledBottleneckIndex idx factor) :=
  Comp.map (fun table => {height :=fun v => (table v).val,exact :=fun v => (table v).property})
    (buildDependentTable (buildScaledMergeHeight idx factor))

theorem buildScaledBottleneckIndex_cost {n k : ℕ} (idx : KruskalMergeIndex n k)
    (factor : ℕ) :
    (buildScaledBottleneckIndex idx factor).cost≤k*(30*(Nat.log 2 factor+1)+12) := by
  change (buildDependentTable (buildScaledMergeHeight idx factor)).cost≤_
  rw [buildDependentTable_cost]
  have h : ((List.finRange k).map (fun v => (buildScaledMergeHeight idx factor v).cost)).sum≤
      ((List.finRange k).map (fun _ => 30*(Nat.log 2 factor+1)+10)).sum :=
    List.sum_le_sum (by intro a ha; exact buildScaledMergeHeight_cost idx factor a)
  simp only [List.map_const',List.length_finRange,List.sum_replicate] at h
  simp only [smul_eq_mul] at h
  nlinarith

theorem ScaledBottleneckIndex.queryReal_eq {n k : ℕ} {idx : KruskalMergeIndex n k}
    {factor : ℕ} (data : ScaledBottleneckIndex idx factor) (u v : Fin n) :
    (data.index.queryReal u v).val=(factor : ℝ)^3*(idx.queryReal u v).val := by
  rw [KruskalMergeIndex.queryReal_val,KruskalMergeIndex.queryReal_val,
    KruskalMergeIndex.query_val,KruskalMergeIndex.query_val]
  change (match idx.forest.lca (idx.leaf u) (idx.leaf v) with
    | none => (⊤ : WithTop ℝ)
    | some w => (data.height w : WithTop ℝ)).untopD 0 = _
  cases hh : idx.forest.lca (idx.leaf u) (idx.leaf v) with
  | none => simp
  | some w => simpa using data.exact w

end SSSP.Primitives
