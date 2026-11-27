import SSSP.Routing.RetainedRealMergeSlices

/-! Erased sorted-run invariant for the concrete bottom-up sort. Lists and
this list pass are mathematical specifications, never operational storage. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

inductive RealSortedRuns {α : Type} (weight : α→ℝ) (width : ℕ) : List α→Prop
  | nil : RealSortedRuns weight width []
  | last {xs : List α} : xs.length≤width → xs.Pairwise (fun a b=>weight a≤weight b) → RealSortedRuns weight width xs
  | cons {xs ys : List α} : xs.length=width → xs.Pairwise (fun a b=>weight a≤weight b) →
      RealSortedRuns weight width ys → RealSortedRuns weight width (xs++ys)

noncomputable def realListMergePass {α : Type} (weight : α→ℝ) (width : ℕ) (positiveWidth : 0<width)
    (values : List α) : List α :=
  if empty : values=[] then [] else
    List.merge (values.take width) ((values.drop width).take width) (fun a b=>decide (weight a≤weight b))++
      realListMergePass weight width positiveWidth ((values.drop width).drop width)
termination_by values.length
decreasing_by
  have lengthPositive : 0<values.length :=List.length_pos_iff.mpr empty
  simp only [List.length_drop]
  omega

@[simp] theorem realListMergePass_nil {α : Type} (weight : α→ℝ) (width : ℕ) (positiveWidth : 0<width) :
    realListMergePass weight width positiveWidth []=[] :=by rw [realListMergePass];simp only [↓reduceDIte]

theorem realListMergePass_short {α : Type} (weight : α→ℝ) (width : ℕ) (positiveWidth : 0<width)
    (values : List α) (short : values.length≤width) : realListMergePass weight width positiveWidth values=values :=by
  by_cases empty : values=[]
  · subst values;exact realListMergePass_nil _ _ _
  · rw [realListMergePass]
    simp only [empty,↓reduceDIte,List.take_of_length_le short,List.drop_eq_nil_of_le short,
      List.take_nil,List.drop_nil,List.merge_right,realListMergePass_nil,List.append_nil]

theorem realListMergePass_pair {α : Type} (weight : α→ℝ) (width : ℕ) (positiveWidth : 0<width)
    (first second rest : List α) (firstSize : first.length=width) (secondSize : second.length=width) :
    realListMergePass weight width positiveWidth (first++(second++rest))=
      List.merge first second (fun a b=>decide (weight a≤weight b))++realListMergePass weight width positiveWidth rest :=by
  have nonempty : first++(second++rest)≠[] :=by
    intro empty
    have length:=congrArg List.length empty
    simp only [List.length_append,List.length_nil,firstSize,secondSize] at length
    omega
  rw [realListMergePass]
  simp only [nonempty,↓reduceDIte]
  have takeFirst : (first++(second++rest)).take width=first :=by rw [←firstSize,List.take_left]
  have dropFirst : (first++(second++rest)).drop width=second++rest :=by rw [←firstSize,List.drop_left]
  have takeSecond : (second++rest).take width=second :=by rw [←secondSize,List.take_left]
  have dropSecond : (second++rest).drop width=rest :=by rw [←secondSize,List.drop_left]
  rw [takeFirst,dropFirst,takeSecond,dropSecond]

theorem realListMergePass_pair_short {α : Type} (weight : α→ℝ) (width : ℕ) (positiveWidth : 0<width)
    (first second : List α) (firstSize : first.length=width) (secondSize : second.length≤width) :
    realListMergePass weight width positiveWidth (first++second)=
      List.merge first second (fun a b=>decide (weight a≤weight b)) :=by
  have nonempty : first++second≠[] :=by
    intro empty
    have length:=congrArg List.length empty
    simp only [List.length_append,List.length_nil,firstSize] at length
    omega
  rw [realListMergePass]
  simp only [nonempty,↓reduceDIte]
  have takeFirst : (first++second).take width=first :=by rw [←firstSize,List.take_left]
  have dropFirst : (first++second).drop width=second :=by rw [←firstSize,List.drop_left]
  rw [takeFirst,dropFirst,List.take_of_length_le secondSize,List.drop_eq_nil_of_le secondSize]
  simp only [realListMergePass_nil,List.append_nil]

theorem realWeightMerge_sorted {α : Type} (weight : α→ℝ) (first second : List α)
    (left : first.Pairwise (fun a b=>weight a≤weight b)) (right : second.Pairwise (fun a b=>weight a≤weight b)) :
    (List.merge first second (fun a b=>decide (weight a≤weight b))).Pairwise (fun a b=>weight a≤weight b) :=by
  simpa only [decide_eq_true_eq] using List.pairwise_merge
    (le:=fun a b=>decide (weight a≤weight b))
    (fun a b c ab bc=>decide_eq_true (le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b=>by simpa only [Bool.or_eq_true,decide_eq_true_eq] using le_total (weight a) (weight b))
    first second (by simpa only [decide_eq_true_eq] using left) (by simpa only [decide_eq_true_eq] using right)

theorem realListMergePass_sorted {α : Type} (weight : α→ℝ) (width : ℕ) (positiveWidth : 0<width)
    (values : List α) (sorted : RealSortedRuns weight width values) :
    RealSortedRuns weight (width+width) (realListMergePass weight width positiveWidth values) :=by
  cases sorted with
  | nil=>rw [realListMergePass_nil];exact .nil
  | last short ordered=>
    rw [realListMergePass_short weight width positiveWidth _ short]
    exact .last (by omega) ordered
  | @cons first tail firstSize firstSorted tailSorted=>
    cases tailSorted with
    | nil=>
      simp only [List.append_nil]
      rw [realListMergePass_short weight width positiveWidth first (by omega)]
      exact .last (by omega) firstSorted
    | last short secondSorted=>
      rw [realListMergePass_pair_short weight width positiveWidth first tail firstSize short]
      exact .last (by rw [List.length_merge,firstSize];omega) (realWeightMerge_sorted _ _ _ firstSorted secondSorted)
    | @cons second rest secondSize secondSorted restSorted=>
      rw [realListMergePass_pair weight width positiveWidth first second rest firstSize secondSize]
      exact .cons (by rw [List.length_merge,firstSize,secondSize]) (realWeightMerge_sorted _ _ _ firstSorted secondSorted)
        (realListMergePass_sorted weight width positiveWidth rest restSorted)
termination_by values.length
decreasing_by simp only [List.length_append] at *;omega

theorem RealSortedRuns.one {α : Type} (weight : α→ℝ) (values : List α) : RealSortedRuns weight 1 values :=by
  induction values with
  | nil=>exact .nil
  | cons x rest ih=>
    exact .cons (xs:=[x]) rfl (by simp) ih

theorem RealSortedRuns.all {α : Type} {weight : α→ℝ} {width : ℕ} {values : List α}
    (sorted : RealSortedRuns weight width values) (short : values.length≤width) :
    values.Pairwise (fun a b=>weight a≤weight b) :=by
  cases sorted with
  | nil=>simp
  | last bound ordered=>exact ordered
  | @cons first rest firstSize firstSorted restSorted=>
    have length : rest.length=0 :=by simp only [List.length_append,firstSize] at short;omega
    have empty : rest=[] :=List.eq_nil_of_length_eq_zero length
    simpa only [empty,List.append_nil] using firstSorted

end SSSP.Routing
