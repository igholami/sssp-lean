import SSSP.Local.OwnerRootValues

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

noncomputable def ownerDecompFromTables (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) (actualA : Finset (Fin G.n))
    (hA : actualA = pivotSetA G T b) (actualCuts : Finset (Fin G.m))
    (hcuts : actualCuts = cutEdgeSet G T (pivotSetA G T b))
    (owners : Fin G.n → Fin G.n) (howner : owners = ownerOf G T b)
    (R r : Fin G.n → ℝ)
    (hR : ∀ v, R v = D_T T v (owners v))
    (hr : ∀ v, r v = b_T T v (owners v)) : OwnerDecomp G T b :=
  let base := mkOwnerDecomp G T b hb
  { hb := hb
    blockSizeWord := b
    blockSizeWord_eq := rfl
    A := actualA
    A_nonempty := by simpa only [base,mkOwnerDecomp,hA] using base.A_nonempty
    A_card_le := by simpa only [base,mkOwnerDecomp,hA] using base.A_card_le
    cutEdges := actualCuts
    cutEdges_sub := by simpa only [base,mkOwnerDecomp,hcuts] using base.cutEdges_sub
    owner := owners
    radiusDist := R
    radiusDist_spec := hR
    radiusMax := r
    radiusMax_spec := hr
    owner_mem_A := by simpa only [base,mkOwnerDecomp,hA,howner] using base.owner_mem_A
    owner_self_of_mem_A := by simpa only [base,mkOwnerDecomp,hA,howner] using base.owner_self_of_mem_A
    owner_reachable := by simpa only [base,mkOwnerDecomp,hcuts,howner] using base.owner_reachable
    owner_eq_iff := by simpa only [base,mkOwnerDecomp,hcuts,howner] using base.owner_eq_iff
    comp_card_lt := by simpa only [base,mkOwnerDecomp,hA] using base.comp_card_lt
    comp_pivot_neighbors_le := by simpa only [base,mkOwnerDecomp,hA] using base.comp_pivot_neighbors_le
    owner_hops_le := by intro v; rw [howner]; exact base.owner_hops_le v
    anypivot_le := by simpa only [base,mkOwnerDecomp,hA,howner] using base.anypivot_le
    pivot_bottleneck_cutEdge := by simpa only [base,mkOwnerDecomp,hA,hcuts] using base.pivot_bottleneck_cutEdge
    corridor_cut_spec := by simpa only [base,mkOwnerDecomp,hA,hcuts,howner] using base.corridor_cut_spec }

theorem ownerDecompFromTables_eq (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) (actualA : Finset (Fin G.n))
    (hA : actualA = pivotSetA G T b) (actualCuts : Finset (Fin G.m))
    (hcuts : actualCuts = cutEdgeSet G T (pivotSetA G T b))
    (owners : Fin G.n → Fin G.n) (howner : owners = ownerOf G T b)
    (R r : Fin G.n → ℝ)
    (hR : ∀ v, R v = D_T T v (owners v))
    (hr : ∀ v, r v = b_T T v (owners v)) :
    ownerDecompFromTables G T b hb actualA hA actualCuts hcuts owners howner R r hR hr =
      mkOwnerDecomp G T b hb := by
  subst actualA actualCuts owners
  have hR' : R = fun v => D_T T v (ownerOf G T b v) := funext hR
  have hr' : r = fun v => b_T T v (ownerOf G T b v) := funext hr
  subst R r
  rfl

noncomputable def buildOwnerDecomp (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) : Comp (OwnerDecomp G T b) := by
  let assignment := buildOwnerAssignmentData G T b
  let radii := buildOwnerRadiusData assignment.val
  let pivots := buildOwnerPivotList assignment.val.corridors
  let actualA : Finset (Fin G.n) := ⟨(pivots.val.1 : Multiset (Fin G.n)),pivots.val.2.1⟩
  let actualCuts : Finset (Fin G.m) :=
    ⟨(assignment.val.cutList : Multiset (Fin G.m)),assignment.val.cutList_nodup⟩
  have hA : actualA = pivotSetA G T b := by
    ext v
    change v ∈ pivots.val.1 ↔ v ∈ pivotSetA G T b
    exact pivots.val.2.2 v
  have hcuts : actualCuts = cutEdgeSet G T (pivotSetA G T b) := by
    have heq : actualCuts = assignment.val.cutList.toFinset := by
      ext e
      exact List.mem_toFinset.symm
    exact heq.trans assignment.val.cutList_spec
  let D := ownerDecompFromTables G T b hb actualA hA actualCuts hcuts assignment.val.owner
    assignment.val.owner_spec radii.val.R radii.val.r radii.val.R_spec radii.val.r_spec
  exact { val := D
          trace := assignment.trace ++ radii.trace ++ pivots.trace }

theorem buildOwnerDecomp_val (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) :
    (buildOwnerDecomp G T b hb).val = mkOwnerDecomp G T b hb := by
  unfold buildOwnerDecomp
  apply ownerDecompFromTables_eq
  · ext v
    change v ∈ (buildOwnerPivotList (buildOwnerAssignmentData G T b).val.corridors).val.1 ↔
      v ∈ pivotSetA G T b
    exact (buildOwnerPivotList (buildOwnerAssignmentData G T b).val.corridors).val.2.2 v
  · calc
      _ = (buildOwnerAssignmentData G T b).val.cutList.toFinset := by
        ext e
        exact List.mem_toFinset.symm
      _ = _ := (buildOwnerAssignmentData G T b).val.cutList_spec
  · exact (buildOwnerAssignmentData G T b).val.owner_spec

theorem buildOwnerDecomp_cost (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) : (buildOwnerDecomp G T b hb).cost ≤ 800 * G.n := by
  let assignment := buildOwnerAssignmentData G T b
  let radii := buildOwnerRadiusData assignment.val
  let pivots := buildOwnerPivotList assignment.val.corridors
  have ha := buildOwnerAssignmentData_cost G T b
  have hr := buildOwnerRadiusData_cost assignment.val
  have hp := collectSeparatorMarks_cost assignment.val.corridors.pivot (List.finRange G.n)
  change pivots.cost ≤ 3 * (List.finRange G.n).length at hp
  simp only [List.length_finRange] at hp
  change assignment.cost ≤ _ at ha
  change radii.cost ≤ _ at hr
  have hn := G.n_pos
  change (assignment.trace ++ radii.trace ++ pivots.trace).length ≤ _
  simp only [List.length_append]
  change assignment.cost + radii.cost + pivots.cost ≤ _
  omega

/-- Public paper-shaped bound; the executed construction is already linear in N. -/
theorem buildOwnerDecomp_cost_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (hb : 1 ≤ b) :
    let D := (buildOwnerDecomp G T b hb).val
    (buildOwnerDecomp G T b hb).cost ≤
      4 * G.m + 800 * G.n + 4 * D.A.card * (1 + Nat.clog 2 (D.A.card + 1)) := by
  have h := buildOwnerDecomp_cost G T b hb
  dsimp only
  omega

end SSSP.Local
