import SSSP.Outer.PreparedOuterAtoms
import SSSP.Outer.OuterPartitionHierarchy
import SSSP.Local.PartitionAtomBounds
import SSSP.Model.TauScaling

/-! Aggregate costs of the actual per-atom incidence preparation and MST runs.
The atom vertex sets are disjoint, and their edge counts sum to at most the
outer state-graph edge count. No per-atom cost budget is substituted for the
implemented constructor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildPreparedOuterAtom buildPreparedOuterAtoms

private theorem conditional_sum_eq_subtype {α : Type} [Fintype α] (predicate : α → Prop) [DecidablePred predicate]
    (cost : ∀a,predicate a → ℕ) :
    (∑a,if ha : predicate a then cost a ha else 0)=∑a : {a //predicate a},cost a.val a.property := by
  let f := fun a => if ha : predicate a then cost a ha else 0
  calc
    _ = ∑a∈Finset.univ.filter predicate,f a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : predicate a <;> simp only [f,ha,↓reduceDIte,↓reduceIte]
    _ = _ := by
      rw [Finset.sum_subtype (p := predicate) (Finset.univ.filter predicate) (by simp)]
      apply Finset.sum_congr rfl
      intro a _
      simp only [f,a.property,↓reduceDIte]

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST) (ctx : OuterGridCtx D cert hmst)

/-- The actual provider includes four cache/flag operations per part plus its
executed positive-graph preparation and MST computations on atom parts. -/
theorem buildPreparedOuterAtoms_cost_state :
    ((buildPreparedOuterAtoms D cert hmst ctx).cost : ℝ) ≤
      2020*(((outerStateGraph D cert hmst).M : ℝ)+
        (outerStateGraph D cert hmst).N*tau (outerStateGraph D cert hmst).N) := by
  let DS := outerStateGraph D cert hmst
  let PH := outerPartitionHierarchy D cert hmst ctx
  let atoms := {p : Fin (outerNumParts D cert hmst ctx) //outerIsAtom D cert hmst ctx p=true}
  let A := fun p : atoms => outerAtom D cert hmst ctx p.val p.property
  have hsumN : (∑p : atoms,(A p).graph.n) ≤ DS.N :=
    PH.atom_vertices_sum_le
  have hsumM : (∑p : atoms,(A p).graph.m) ≤ DS.M :=
    outerAtom_edges_sum_le D cert hmst ctx
  have hparts : outerNumParts D cert hmst ctx ≤ DS.N :=
    (outerPartConstruction D cert hmst ctx).val.size_le
  have hn : ∀p : atoms,(A p).graph.n ≤ DS.N := by
    intro p
    exact (Finset.single_le_sum (fun q _ => Nat.zero_le ((A q).graph.n)) (Finset.mem_univ p)).trans hsumN
  have hwork : (∑p : atoms,((buildPreparedOuterAtom D cert hmst ctx p.val p.property).cost : ℝ)) ≤
      2010*((∑p : atoms,((A p).graph.m : ℝ))+
        (∑p : atoms,((A p).graph.n : ℝ))*tau DS.N) := by
    calc
      _ ≤ ∑p : atoms,2010*(((A p).graph.m : ℝ)+((A p).graph.n : ℝ)*tau DS.N) := by
        apply Finset.sum_le_sum
        intro p _
        have hc := buildPreparedOuterAtom_cost D cert hmst ctx p.val p.property
        have ht := tau_mono (hn p)
        have hm := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (A p).graph.n : (0:ℝ)≤_)
        change ((buildPreparedOuterAtom D cert hmst ctx p.val p.property).cost : ℝ)≤
          2010*(((A p).graph.m : ℝ)+((A p).graph.n : ℝ)*tau (A p).graph.n) at hc
        have hs : ((A p).graph.m : ℝ)+((A p).graph.n : ℝ)*tau (A p).graph.n ≤
            ((A p).graph.m : ℝ)+((A p).graph.n : ℝ)*tau DS.N := by linarith
        exact hc.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
      _ = _ := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
  have hnR : (∑p : atoms,((A p).graph.n : ℝ)) ≤ (DS.N : ℝ) := by exact_mod_cast hsumN
  have hmR : (∑p : atoms,((A p).graph.m : ℝ)) ≤ (DS.M : ℝ) := by exact_mod_cast hsumM
  have hpR : (outerNumParts D cert hmst ctx : ℝ) ≤ (DS.N : ℝ) := by exact_mod_cast hparts
  have hweighted := mul_le_mul_of_nonneg_right hnR (tau_pos DS.N).le
  have hwork' : (∑p : atoms,((buildPreparedOuterAtom D cert hmst ctx p.val p.property).cost : ℝ)) ≤
      2010*((DS.M : ℝ)+(DS.N : ℝ)*tau DS.N) := by nlinarith
  have hcost := buildPreparedOuterAtoms_cost D cert hmst ctx
  rw [←List.ofFn_eq_map,List.sum_ofFn,
    conditional_sum_eq_subtype (fun p => outerIsAtom D cert hmst ctx p=true)
      (fun p hp => (buildPreparedOuterAtom D cert hmst ctx p hp).cost)] at hcost
  have hcostR : ((buildPreparedOuterAtoms D cert hmst ctx).cost : ℝ)=
      4*(outerNumParts D cert hmst ctx : ℝ)+
        ∑p : atoms,((buildPreparedOuterAtom D cert hmst ctx p.val p.property).cost : ℝ) := by
    exact_mod_cast hcost
  rw [hcostR]
  change _ ≤ 2020*((DS.M : ℝ)+(DS.N : ℝ)*tau DS.N)
  have hnt := mul_le_mul_of_nonneg_left (tau_ge_two DS.N) (Nat.cast_nonneg DS.N : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤DS.M := Nat.cast_nonneg _
  have hn0 : (0:ℝ)≤DS.N := Nat.cast_nonneg _
  nlinarith

/-- Fold the outer state graph size bounds into the physical input size. -/
theorem buildPreparedOuterAtoms_cost_le :
    ((buildPreparedOuterAtoms D cert hmst ctx).cost : ℝ) ≤
      40000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let DS := outerStateGraph D cert hmst
  have hc := buildPreparedOuterAtoms_cost_state D cert hmst ctx
  have hN := outerStateGraph_N_le D cert hmst
  have hM := outerStateGraph_M_le D cert hmst
  have hnR : (DS.N : ℝ) ≤ 6*(G.n : ℝ) := by exact_mod_cast hN
  have hmR : (DS.M : ℝ) ≤ 8*(G.m : ℝ)+12*(G.n : ℝ) := by exact_mod_cast hM
  have ht : tau DS.N ≤ 2*tau G.n :=
    (tau_mono hN).trans (SSSP.Model.tau_six_mul_le G.n)
  have hweighted : (DS.N : ℝ)*tau DS.N ≤ 12*(G.n : ℝ)*tau G.n := by
    have hh := mul_le_mul hnR ht (tau_pos DS.N).le (show (0:ℝ)≤6*(G.n : ℝ) by positivity)
    nlinarith
  change ((buildPreparedOuterAtoms D cert hmst ctx).cost : ℝ)≤
    2020*((DS.M : ℝ)+(DS.N : ℝ)*tau DS.N) at hc
  have hnt := mul_le_mul_of_nonneg_left (tau_ge_two G.n) (Nat.cast_nonneg G.n : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤G.m := Nat.cast_nonneg _
  have hn0 : (0:ℝ)≤G.n := Nat.cast_nonneg _
  nlinarith

end SSSP.Outer
