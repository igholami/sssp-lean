import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Model.Graph
import SSSP.Primitives.MST
import SSSP.Local.OwnerDecomposition
import SSSP.Routing.CriticalEdges
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Edge Classification, Auxiliary Metric, and the Owner Coordinate (Sections 7.1 and 7.2)

Formalizes Sections 7.1 and 7.2 of the SSSP paper:
1. **Projected interowner pivot graph** (`projectedPivotGraph`): projects every interowner edge
   `e` (`owner (u e) ≠ owner (v e)`) to a pivot edge of weight `A_e = R_x + w_e + R_y ≤ (2h + 1) w_e`,
   and unfolds any projected pivot walk into a physical walk in `G` of exact same length.
2. **Certified detour assignment & edge classification (Lemma 7.1 / `lem:macro`)**:
   given a `RouteCertificate` on `projectedPivotGraph`, defines `λ_e`, `d_e = P * λ_e` (0 on
   intraowner edges), outer macro (`isOuterMacro`) vs radial (`isOuterRadial`) edges, and proves:
   - Every corridor cut edge `f ∈ D.cutEdges` is macro.
   - Every macro edge satisfies `λ_e / (2h + 1) ≤ w_e < 2 * P * λ_e`.
3. **Auxiliary graph `auxGraph`, owner-spoke MST `auxMST`, and owner coordinate `J`
   (Lemma 7.2 / `lem:coordinate`)**:
   - Contracts `D.A` to a single root vertex `rootA`, keeps all non-loop-at-`rootA` radial edges
     with auxiliary weight `w'_e = w_e + d_e`.
   - Proves the general MST cycle-property sufficiency theorem (`isMST_of_cycle_property`) and
     shows the retained owner MST spokes form an MST `auxMST` of `auxGraph` with exact root
     bottleneck `b_{T'}(v, rootA) = r_v` and root distance `D_{T'}(v, rootA) = R_v`.
   - Defines `J v = d_{w'}(v, rootA)` and proves physical unfolding (`G.dist v (owner v) ≤ J v`),
     the sandwich bound (`r_v ≤ J v ≤ R_v ≤ h * r_v`), and the Lipschitz bound
     (`|J x - J y| ≤ (3/2) * w_e` on every radial edge).
-/

set_option autoImplicit false

namespace SSSP.Auxiliary

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

/-! ## Section 0: Walk Transport Helper and MST Cycle-Property Sufficiency -/

section Helpers

/-- Transport endpoints of a `Multigraph.Walk` along equalities. -/
def walkCast {H : Multigraph} {x₁ y₁ x₂ y₂ : Fin H.n} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (p : H.Walk x₁ y₁) : H.Walk x₂ y₂ :=
  hx ▸ hy ▸ p

@[simp] theorem walkCast_len {H : Multigraph} {x₁ y₁ x₂ y₂ : Fin H.n}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : H.Walk x₁ y₁) :
    (walkCast hx hy p).len = p.len := by
  subst hx; subst hy; rfl

@[simp] theorem walkCast_maxEdge {H : Multigraph} {x₁ y₁ x₂ y₂ : Fin H.n}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : H.Walk x₁ y₁) :
    (walkCast hx hy p).maxEdge = p.maxEdge := by
  subst hx; subst hy; rfl

@[simp] theorem walkCast_support {H : Multigraph} {x₁ y₁ x₂ y₂ : Fin H.n}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : H.Walk x₁ y₁) :
    (walkCast hx hy p).support = p.support := by
  subst hx; subst hy; rfl

@[simp] theorem walkCast_usesOnly {H : Multigraph} {E : Finset (Fin H.m)}
    {x₁ y₁ x₂ y₂ : Fin H.n} (hx : x₁ = x₂) (hy : y₁ = y₂) (p : H.Walk x₁ y₁) :
    WalkUsesOnly E (walkCast hx hy p) ↔ WalkUsesOnly E p := by
  subst hx; subst hy; rfl

/-- **MST Cycle-Property Sufficiency**: If a spanning tree `T` of a connected multigraph `H`
satisfies `b_T T (H.u e) (H.v e) ≤ H.w e` for every edge `e : Fin H.m`, then `T` is a
minimum spanning tree of `H`. -/
theorem isMST_of_cycle_property {H : Multigraph} (hn : 1 ≤ H.n) (T : SpanningTree H)
    (hcyc : ∀ e : Fin H.m, b_T T (H.u e) (H.v e) ≤ H.w e) : T.IsMST := by
  have hgen : ∀ k (S : SpanningTree H), (T.edges \ S.edges).card = k →
      T.totalWeight ≤ S.totalWeight := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hk
      by_cases h0 : (T.edges \ S.edges).card = 0
      · have hsub : T.edges ⊆ S.edges :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        have hcardT := T.card_edges hn
        have hcardS := S.card_edges hn
        have heq : T.edges = S.edges := Finset.eq_of_subset_of_card_le hsub (by omega)
        simp [SpanningTree.totalWeight, heq]
      · have hne : (T.edges \ S.edges).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨e, he_sdiff⟩ := hne
        obtain ⟨heT, heNotS⟩ := Finset.mem_sdiff.mp he_sdiff
        have hsep : (H.u e ∈ fundamentalCut T e ∧ H.v e ∉ fundamentalCut T e) ∨
            (H.u e ∉ fundamentalCut T e ∧ H.v e ∈ fundamentalCut T e) :=
          Or.inl ⟨u_mem_fundamentalCut T e, v_notMem_fundamentalCut T heT⟩
        obtain ⟨f, hf_path, hf_cross⟩ :=
          walk_exists_cut_edge (fundamentalCut T e) (treePath S (H.u e) (H.v e)) hsep
        have hfS : f ∈ S.edges :=
          (walkUsesOnly_iff_mem_edgeList S.edges _).mp (treePath_usesOnly S (H.u e) (H.v e)) f hf_path
        have hfe : f ≠ e := fun h => heNotS (h ▸ hfS)
        have hfNotT : f ∉ T.edges := fun hfT =>
          not_crossesCut_of_mem_erase T (Finset.mem_erase.mpr ⟨hfe, hfT⟩) hf_cross
        have he_on_Tf : e ∈ (treePath T (H.u f) (H.v f)).edgeList :=
          (mem_treePath_edgeList_iff_separates T heT (H.u f) (H.v f)).mpr hf_cross
        have hwe_le_wf : H.w e ≤ H.w f := by
          have h1 : H.w e ≤ b_T T (H.u f) (H.v f) :=
            walk_w_le_maxEdge_of_mem_edgeList (treePath T (H.u f) (H.v f)) he_on_Tf
          exact h1.trans (hcyc f)
        have he_cross_Sf : CrossesCut H (fundamentalCut S f) e :=
          treePath_edge_separates S hf_path
        let S' : SpanningTree H := S.exchangeCut hn hfS he_cross_Sf
        have hen_er : e ∉ S.edges.erase f := fun hm => heNotS (Finset.mem_of_mem_erase hm)
        have hsumS' : S'.totalWeight = (∑ g ∈ S.edges.erase f, H.w g) + H.w e := by
          simp only [S', SpanningTree.exchangeCut, SpanningTree.ofConnectedCard,
            SpanningTree.totalWeight, Finset.sum_insert hen_er]
          ring
        have hsumS : S.totalWeight = (∑ g ∈ S.edges.erase f, H.w g) + H.w f := by
          simp only [SpanningTree.totalWeight]
          rw [← Finset.add_sum_erase _ _ hfS]; ring
        have hS'_le : S'.totalWeight ≤ S.totalWeight := by linarith
        have hsdiff_eq : T.edges \ S'.edges = (T.edges \ S.edges).erase e := by
          ext g
          simp only [S', SpanningTree.exchangeCut, SpanningTree.ofConnectedCard,
            Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hgT, hgn⟩
            refine ⟨fun hge => hgn (Or.inl hge), hgT, fun hgS => hgn (Or.inr ⟨?_, hgS⟩)⟩
            intro hgf; exact hfNotT (hgf ▸ hgT)
          · rintro ⟨hge, hgT, hgNotS⟩
            refine ⟨hgT, ?_⟩
            rintro (rfl | ⟨_, hgS⟩)
            · exact hge rfl
            · exact hgNotS hgS
        have hcard_lt : (T.edges \ S'.edges).card < k := by
          rw [hsdiff_eq, ← hk]
          exact Finset.card_erase_lt_of_mem he_sdiff
        exact (ih _ hcard_lt S' rfl).trans hS'_le
  intro S
  exact hgen _ S rfl

end Helpers

/-! ## Section 1: Projected Interowner Pivot Graph -/

section ProjectedPivotGraph

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ} (D : OwnerDecomp G T b)

/-- Ordered duplicate-free list of all pivots in `D.A`. -/
noncomputable def pivotList : List (Fin G.n) :=
  (List.finRange G.n).filter (fun v => decide (v ∈ D.A))

theorem pivotList_nodup : (pivotList D).Nodup :=
  (List.nodup_finRange G.n).filter _

theorem mem_pivotList_iff (v : Fin G.n) : v ∈ pivotList D ↔ v ∈ D.A := by
  simp [pivotList]

theorem pivotList_length : (pivotList D).length = D.A.card := by
  rw [← List.toFinset_card_of_nodup (pivotList_nodup D)]
  congr 1; ext v
  simp [mem_pivotList_iff]

/-- Map a pivot index `i : Fin D.A.card` to its pivot vertex in `G`. -/
noncomputable def pivotVert (i : Fin D.A.card) : Fin G.n :=
  (pivotList D)[i.val]'(by rw [pivotList_length]; exact i.isLt)

theorem pivotVert_mem_A (i : Fin D.A.card) : pivotVert D i ∈ D.A :=
  (mem_pivotList_iff D _).mp (List.getElem_mem _)

theorem pivotVert_inj : Function.Injective (pivotVert D) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (pivotList_nodup D)).mp hij)

/-- Map a pivot vertex `p ∈ D.A` to its index in `Fin D.A.card`. -/
noncomputable def pivotIdx (p : Fin G.n) (hp : p ∈ D.A) : Fin D.A.card :=
  ⟨(pivotList D).idxOf p, by
    rw [← pivotList_length D]
    exact List.idxOf_lt_length_iff.mpr ((mem_pivotList_iff D p).mpr hp)⟩

@[simp] theorem pivotVert_pivotIdx (p : Fin G.n) (hp : p ∈ D.A) :
    pivotVert D (pivotIdx D p hp) = p := by
  unfold pivotVert pivotIdx
  exact List.getElem_idxOf _

@[simp] theorem pivotIdx_pivotVert (i : Fin D.A.card) :
    pivotIdx D (pivotVert D i) (pivotVert_mem_A D i) = i := by
  apply pivotVert_inj D
  exact pivotVert_pivotIdx D (pivotVert D i) (pivotVert_mem_A D i)

/-- Index of `D.owner v` in `Fin D.A.card`. -/
noncomputable def ownerIdx (v : Fin G.n) : Fin D.A.card :=
  pivotIdx D (D.owner v) (D.owner_mem_A v)

@[simp] theorem pivotVert_ownerIdx (v : Fin G.n) : pivotVert D (ownerIdx D v) = D.owner v :=
  pivotVert_pivotIdx D (D.owner v) (D.owner_mem_A v)

theorem ownerIdx_eq_iff (x y : Fin G.n) : ownerIdx D x = ownerIdx D y ↔ D.owner x = D.owner y := by
  constructor
  · intro h
    have := congrArg (pivotVert D) h
    simpa [pivotVert_ownerIdx] using this
  · intro h
    apply pivotVert_inj D
    simpa [pivotVert_ownerIdx] using h

/-- Interowner edge test: `D.owner (G.u e) ≠ D.owner (G.v e)`. -/
noncomputable def isInterowner (e : Fin G.m) : Bool :=
  decide (D.owner (G.u e) ≠ D.owner (G.v e))

/-- Duplicate-free list of all interowner edges of `G`. -/
noncomputable def interownerEdgeList : List (Fin G.m) :=
  (List.finRange G.m).filter (isInterowner D)

theorem interownerEdgeList_nodup : (interownerEdgeList D).Nodup :=
  (List.nodup_finRange G.m).filter _

theorem mem_interownerEdgeList_iff (e : Fin G.m) :
    e ∈ interownerEdgeList D ↔ D.owner (G.u e) ≠ D.owner (G.v e) := by
  simp [interownerEdgeList, isInterowner]

/-- Original edge index in `G` of the `j`-th projected interowner edge. -/
noncomputable def projOrigEdge (j : Fin (interownerEdgeList D).length) : Fin G.m :=
  (interownerEdgeList D)[j.val]'j.isLt

theorem projOrigEdge_interowner (j : Fin (interownerEdgeList D).length) :
    D.owner (G.u (projOrigEdge D j)) ≠ D.owner (G.v (projOrigEdge D j)) :=
  (mem_interownerEdgeList_iff D _).mp (List.getElem_mem j.isLt)

theorem projOrigEdge_inj : Function.Injective (projOrigEdge D) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (interownerEdgeList_nodup D)).mp hij)

/-- Projected pivot-edge weight `A_e = R_x + w(e) + R_y`. -/
noncomputable def projWeight (e : Fin G.m) : ℝ :=
  D.R (G.u e) + G.w e + D.R (G.v e)

theorem projWeight_pos (e : Fin G.m) : 0 < projWeight D e := by
  unfold projWeight
  have h1 := D.R_nonneg (G.u e)
  have h2 := G.w_pos e
  have h3 := D.R_nonneg (G.v e)
  linarith

/-- Projected weight bound: for any interowner edge `e` in an MST `T`,
`A_e = R_x + w(e) + R_y ≤ (2h + 1) * w(e)`. -/
theorem projWeight_le_of_interowner (hmst : T.IsMST) {e : Fin G.m}
    (hne : D.owner (G.u e) ≠ D.owner (G.v e)) :
    projWeight D e ≤ (2 * (D.h : ℝ) + 1) * G.w e := by
  have ⟨hru, hrv, _⟩ := D.intercell_bounds hmst (Or.inl ⟨rfl, rfl⟩) hne
  have hRu := D.R_le_h_mul_r (G.u e)
  have hRv := D.R_le_h_mul_r (G.v e)
  have hh_nn : (0 : ℝ) ≤ (D.h : ℝ) := Nat.cast_nonneg _
  have h1 : D.R (G.u e) ≤ (D.h : ℝ) * G.w e := hRu.trans (mul_le_mul_of_nonneg_left hru hh_nn)
  have h2 : D.R (G.v e) ≤ (D.h : ℝ) * G.w e := hRv.trans (mul_le_mul_of_nonneg_left hrv hh_nn)
  unfold projWeight
  linarith

/-- The projected interowner pivot graph `PivotGraph` on `|A|` pivot vertices (Section 7.1). -/
noncomputable def projectedPivotGraph : PivotGraph where
  t := D.A.card
  M := (interownerEdgeList D).length
  u := fun j => ownerIdx D (G.u (projOrigEdge D j))
  v := fun j => ownerIdx D (G.v (projOrigEdge D j))
  loopless := fun j h => projOrigEdge_interowner D j ((ownerIdx_eq_iff D _ _).mp h)
  a := fun j => projWeight D (projOrigEdge D j)
  a_pos := fun j => projWeight_pos D (projOrigEdge D j)

/-- Index of an interowner edge `e` in `projectedPivotGraph D`. -/
noncomputable def edgeProjIdx (e : Fin G.m) (hne : D.owner (G.u e) ≠ D.owner (G.v e)) :
    Fin (projectedPivotGraph D).M :=
  ⟨(interownerEdgeList D).idxOf e,
    List.idxOf_lt_length_iff.mpr ((mem_interownerEdgeList_iff D e).mpr hne)⟩

@[simp] theorem projOrigEdge_edgeProjIdx (e : Fin G.m) (hne : D.owner (G.u e) ≠ D.owner (G.v e)) :
    projOrigEdge D (edgeProjIdx D e hne) = e :=
  List.getElem_idxOf _

/-- Physical unfolding of a single projected pivot edge: a walk of exact length `A_e`
between its two owner pivots in `G`. -/
noncomputable def unfoldProjEdge {i₁ i₂ : Fin (projectedPivotGraph D).t}
    {j : Fin (projectedPivotGraph D).M}
    (hstep : (projectedPivotGraph D).EdgeStep i₁ i₂ j) :
    { w : G.toMultigraph.Walk (pivotVert D i₁) (pivotVert D i₂) //
      w.len = (projectedPivotGraph D).a j } := by
  let e := projOrigEdge D j
  have hlen_u : (treePath T (D.owner (G.u e)) (G.u e)).len = D.R (G.u e) :=
    by rw [D.R_eq]; exact D_T_comm T (D.owner (G.u e)) (G.u e)
  have hlen_v : (treePath T (G.v e) (D.owner (G.v e))).len = D.R (G.v e) := (D.R_eq _).symm
  let wFwd : G.toMultigraph.Walk (D.owner (G.u e)) (D.owner (G.v e)) :=
    (treePath T (D.owner (G.u e)) (G.u e)).append
      (.cons e (Or.inl ⟨rfl, rfl⟩) (treePath T (G.v e) (D.owner (G.v e))))
  have hwFwd_len : wFwd.len = projWeight D e := by
    simp only [wFwd, Multigraph.Walk.len_append, Multigraph.Walk.len, hlen_u, hlen_v, projWeight]
    ring
  by_cases hdir : (projectedPivotGraph D).u j = i₁ ∧ (projectedPivotGraph D).v j = i₂
  · have h1 : D.owner (G.u e) = pivotVert D i₁ := by
      rw [← hdir.1]; exact (pivotVert_ownerIdx D (G.u e)).symm
    have h2 : D.owner (G.v e) = pivotVert D i₂ := by
      rw [← hdir.2]; exact (pivotVert_ownerIdx D (G.v e)).symm
    exact ⟨walkCast h1 h2 wFwd, by rw [walkCast_len, hwFwd_len]; rfl⟩
  · have hrev : (projectedPivotGraph D).u j = i₂ ∧ (projectedPivotGraph D).v j = i₁ :=
      hstep.resolve_left hdir
    have h1 : D.owner (G.v e) = pivotVert D i₁ := by
      rw [← hrev.2]; exact (pivotVert_ownerIdx D (G.v e)).symm
    have h2 : D.owner (G.u e) = pivotVert D i₂ := by
      rw [← hrev.1]; exact (pivotVert_ownerIdx D (G.u e)).symm
    exact ⟨walkCast h1 h2 wFwd.reverse, by
      rw [walkCast_len, Multigraph.Walk.len_reverse, hwFwd_len]; rfl⟩

/-- Physical unfolding of any projected pivot walk into a physical walk in `G` of exact
same total length. -/
noncomputable def unfoldPivotWalk :
    ∀ {i₁ i₂ : Fin (projectedPivotGraph D).t} (p : (projectedPivotGraph D).Walk i₁ i₂),
      { w : G.toMultigraph.Walk (pivotVert D i₁) (pivotVert D i₂) // w.len = p.len }
  | _, _, .nil i => ⟨.nil (pivotVert D i), rfl⟩
  | _, _, .cons j hstep rest =>
    let ⟨w₁, hw₁⟩ := unfoldProjEdge D hstep
    let ⟨w₂, hw₂⟩ := unfoldPivotWalk rest
    ⟨w₁.append w₂, by rw [Multigraph.Walk.len_append, hw₁, hw₂]; rfl⟩

end ProjectedPivotGraph

/-! ## Section 2: Certified Detour Assignment and Lemma 7.1 (`lem:macro`) -/

section DetourAndMacro

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Certificate name `λ_e` assigned to edge `e` (`0` for intraowner edges). -/
noncomputable def lambdaEdge (e : Fin G.m) : ℝ :=
  if hne : D.owner (G.u e) ≠ D.owner (G.v e) then
    cert.certWeight (edgeProjIdx D e hne)
  else 0

/-- Certified detour upper bound `d_e = P * λ_e` (`0` for intraowner edges). -/
noncomputable def dEdge (e : Fin G.m) : ℝ :=
  cert.P * lambdaEdge D cert e

theorem lambdaEdge_pos_of_interowner {e : Fin G.m}
    (hne : D.owner (G.u e) ≠ D.owner (G.v e)) : 0 < lambdaEdge D cert e := by
  unfold lambdaEdge
  split_ifs
  unfold RouteCertificate.certWeight
  obtain ⟨j, hj⟩ := cert.mem_range (edgeProjIdx D e hne)
  rw [← hj]
  exact (projectedPivotGraph D).a_pos j

theorem lambdaEdge_nonneg (e : Fin G.m) : 0 ≤ lambdaEdge D cert e := by
  by_cases hne : D.owner (G.u e) ≠ D.owner (G.v e)
  · exact le_of_lt (lambdaEdge_pos_of_interowner D cert hne)
  · unfold lambdaEdge; split_ifs; rfl

theorem dEdge_nonneg (e : Fin G.m) : 0 ≤ dEdge D cert e :=
  mul_nonneg (show 0≤cert.P from Nat.cast_nonneg cert.pCeil) (lambdaEdge_nonneg D cert e)

theorem lambdaEdge_eq_zero_of_intraowner {e : Fin G.m}
    (heq : D.owner (G.u e) = D.owner (G.v e)) : lambdaEdge D cert e = 0 := by
  unfold lambdaEdge
  split_ifs with h
  · exact absurd heq h
  · rfl

theorem dEdge_eq_zero_of_intraowner {e : Fin G.m}
    (heq : D.owner (G.u e) = D.owner (G.v e)) : dEdge D cert e = 0 := by
  simp only [dEdge, lambdaEdge_eq_zero_of_intraowner D cert heq,mul_zero]

theorem lambdaEdge_le_projWeight {e : Fin G.m}
    (hne : D.owner (G.u e) ≠ D.owner (G.v e)) :
    lambdaEdge D cert e ≤ projWeight D e := by
  unfold lambdaEdge
  split_ifs
  unfold RouteCertificate.certWeight
  have hle := cert.le_weight (edgeProjIdx D e hne)
  simpa [projectedPivotGraph, projOrigEdge_edgeProjIdx] using hle

/-- Every edge `e` has a certified physical walk in `G` between `D.owner (G.u e)` and
`D.owner (G.v e)` of length at most `dEdge D cert e`. -/
theorem dEdge_certifies_physical_walk (e : Fin G.m) :
    ∃ w : G.toMultigraph.Walk (D.owner (G.u e)) (D.owner (G.v e)), w.len ≤ dEdge D cert e := by
  by_cases hne : D.owner (G.u e) ≠ D.owner (G.v e)
  · let j := edgeProjIdx D e hne
    obtain ⟨p, hp⟩ := cert.exists_walk j
    obtain ⟨w, hw⟩ := unfoldPivotWalk D p
    have hu : pivotVert D ((projectedPivotGraph D).u j) = D.owner (G.u e) := by
      simp [projectedPivotGraph, j, pivotVert_ownerIdx]
    have hv : pivotVert D ((projectedPivotGraph D).v j) = D.owner (G.v e) := by
      simp [projectedPivotGraph, j, pivotVert_ownerIdx]
    refine ⟨walkCast hu hv w, ?_⟩
    rw [walkCast_len, hw]
    unfold dEdge lambdaEdge
    split_ifs
    exact hp
  · push Not at hne
    refine ⟨walkCast rfl hne (.nil (D.owner (G.u e))), ?_⟩
    rw [walkCast_len, dEdge_eq_zero_of_intraowner D cert hne]
    rfl

theorem dEdge_certifies_physical_walk_step {x y : Fin G.n} {e : Fin G.m}
    (hstep : G.toMultigraph.EdgeStep x y e) :
    ∃ w : G.toMultigraph.Walk (D.owner x) (D.owner y), w.len ≤ dEdge D cert e := by
  obtain ⟨w, hw⟩ := dEdge_certifies_physical_walk D cert e
  rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨w, hw⟩
  · exact ⟨w.reverse, by rw [Multigraph.Walk.len_reverse]; exact hw⟩

/-- Outer macro edge classification (Section 7.1): an interowner edge with `w(e) < 2 * d_e`. -/
noncomputable def isOuterMacro (e : Fin G.m) : Bool :=
  decide (D.owner (G.u e) ≠ D.owner (G.v e) ∧ G.w e < 2 * dEdge D cert e)

/-- Outer radial edge classification (Section 7.1): complement of outer macro. -/
noncomputable def isOuterRadial (e : Fin G.m) : Bool :=
  !isOuterMacro D cert e

theorem isOuterMacro_iff (e : Fin G.m) :
    isOuterMacro D cert e = true ↔
      D.owner (G.u e) ≠ D.owner (G.v e) ∧ G.w e < 2 * dEdge D cert e := by
  simp [isOuterMacro]

theorem isOuterRadial_of_intraowner {e : Fin G.m}
    (heq : D.owner (G.u e) = D.owner (G.v e)) : isOuterRadial D cert e = true := by
  simp [isOuterRadial, isOuterMacro, heq]

theorem two_mul_dEdge_le_of_radial {e : Fin G.m}
    (hrad : isOuterRadial D cert e = true) : 2 * dEdge D cert e ≤ G.w e := by
  by_cases hne : D.owner (G.u e) ≠ D.owner (G.v e)
  · simp only [isOuterRadial, Bool.not_eq_true', isOuterMacro, decide_eq_false_iff_not, not_and,
      not_lt] at hrad
    exact hrad hne
  · push Not at hne
    rw [dEdge_eq_zero_of_intraowner D cert hne]
    linarith [G.w_pos e]

/-- **Lemma 7.1 (`lem:macro`), part 1**: Every deleted corridor cut edge `f ∈ D.cutEdges`
is classified as macro. -/
theorem cutEdge_isOuterMacro (hmst : T.IsMST) {f : Fin G.m} (hf : f ∈ D.cutEdges) :
    isOuterMacro D cert f = true := by
  obtain ⟨p, _, q, _, hpq, _, hfw, hor⟩ := D.corridor_cut_spec f hf
  have hne : D.owner (G.u f) ≠ D.owner (G.v f) := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hpq
    · exact hpq.symm
  obtain ⟨w, hw⟩ := dEdge_certifies_physical_walk D cert f
  have hbt : b_T T (D.owner (G.u f)) (D.owner (G.v f)) ≤ dEdge D cert f :=
    (mst_bottleneck_le hmst w).trans (w.maxEdge_le_len.trans hw)
  have hbt_eq : b_T T (D.owner (G.u f)) (D.owner (G.v f)) = G.w f := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hfw.symm
    · rw [b_T_comm]; exact hfw.symm
  rw [hbt_eq] at hbt
  have hpos := G.w_pos f
  exact (isOuterMacro_iff D cert f).mpr ⟨hne, by linarith⟩

/-- **Lemma 7.1 (`lem:macro`), part 2**: Every macro edge `e` satisfies
`λ_e / (2h + 1) ≤ w(e) < 2 * P * λ_e`. -/
theorem macro_weight_bounds (hmst : T.IsMST) {e : Fin G.m}
    (hm : isOuterMacro D cert e = true) :
    lambdaEdge D cert e / (2 * (D.h : ℝ) + 1) ≤ G.w e ∧
      G.w e < 2 * cert.P * lambdaEdge D cert e := by
  obtain ⟨hne, hlt⟩ := (isOuterMacro_iff D cert e).mp hm
  refine ⟨?_, by simpa only [dEdge, mul_assoc] using hlt⟩
  have h1 : lambdaEdge D cert e ≤ projWeight D e := lambdaEdge_le_projWeight D cert hne
  have h2 : projWeight D e ≤ (2 * (D.h : ℝ) + 1) * G.w e :=
    projWeight_le_of_interowner D hmst hne
  have hden : (0 : ℝ) < 2 * (D.h : ℝ) + 1 := by positivity
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- Computing `d_e = 2^pExp * λ_e` for a single certificate name via repeated doubling
takes `pExp` real additions (Section 7.1). -/
noncomputable def computeDetourPow2 (pExp : ℕ) (lam : ℝ) : Comp ℝ :=
  Comp.doubleReal pExp lam

theorem computeDetourPow2_val (pExp : ℕ) (lam : ℝ) :
    (computeDetourPow2 pExp lam).val = (2 : ℝ) ^ pExp * lam :=
  Comp.doubleReal_val pExp lam

theorem computeDetourPow2_cost (pExp : ℕ) (lam : ℝ) :
    (computeDetourPow2 pExp lam).cost = 5*pExp+2 :=
  Comp.doubleReal_cost pExp lam

end DetourAndMacro

/-! ## Section 3: Auxiliary Graph `auxGraph`, Owner-Spoke MST `T'`, and Owner Coordinate `J` (Lemma 7.2) -/

section AuxiliaryGraphAndCoordinate

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Duplicate-free list of all non-pivot vertices `V \ D.A`. -/
noncomputable def nonPivotList : List (Fin G.n) :=
  (List.finRange G.n).filter (fun v => decide (v ∉ D.A))

theorem nonPivotList_nodup : (nonPivotList D).Nodup :=
  (List.nodup_finRange G.n).filter _

theorem mem_nonPivotList_iff (v : Fin G.n) : v ∈ nonPivotList D ↔ v ∉ D.A := by
  simp [nonPivotList]

theorem nonPivotList_length_add_card : (nonPivotList D).length + D.A.card = G.n := by
  have htf : (nonPivotList D).toFinset = Finset.univ \ D.A := by
    ext v; simp [mem_nonPivotList_iff]
  rw [← List.toFinset_card_of_nodup (nonPivotList_nodup D), htf,
    Finset.card_sdiff_of_subset (Finset.subset_univ D.A), Finset.card_univ, Fintype.card_fin]
  have hle : D.A.card ≤ G.n := by
    calc D.A.card ≤ (Finset.univ : Finset (Fin G.n)).card := Finset.card_le_univ _
      _ = G.n := Fintype.card_fin G.n
  omega

/-- Number of vertices in the auxiliary graph: `|V \ A| + 1 = N - |A| + 1`. -/
noncomputable abbrev auxN : ℕ := (nonPivotList D).length + 1

theorem auxN_pos : 1 ≤ auxN D := Nat.succ_pos _

theorem auxN_le_n : auxN D ≤ G.n := by
  have h1 := nonPivotList_length_add_card D
  have h2 : 1 ≤ D.A.card := Finset.card_pos.mpr D.A_nonempty
  dsimp only [auxN]; omega

/-- The identified common pivot vertex `a` (`0 : Fin (auxN D)`). -/
noncomputable def rootA : Fin (auxN D) := ⟨0, auxN_pos D⟩

/-- Projection from original vertices `Fin G.n` to auxiliary vertices `Fin (auxN D)`,
identifying all pivots `D.A` to `rootA D`. -/
noncomputable def auxProj (v : Fin G.n) : Fin (auxN D) :=
  if hv : v ∈ D.A then rootA D
  else
    ⟨(nonPivotList D).idxOf v + 1,
      Nat.succ_lt_succ (List.idxOf_lt_length_iff.mpr ((mem_nonPivotList_iff D v).mpr hv))⟩

/-- Inverse lift from auxiliary vertices to `Fin G.n` (bijective on non-root vertices). -/
noncomputable def auxLift (x : Fin (auxN D)) : Fin G.n :=
  if hx : x.val = 0 then D.A_nonempty.choose
  else (nonPivotList D)[x.val - 1]'(by have := x.isLt; dsimp only [auxN] at this; omega)

theorem auxProj_eq_rootA_iff (v : Fin G.n) : auxProj D v = rootA D ↔ v ∈ D.A := by
  unfold auxProj rootA
  split_ifs with hv
  · simp [hv]
  · simp [Fin.ext_iff, hv]

theorem auxProj_of_mem_A {p : Fin G.n} (hp : p ∈ D.A) : auxProj D p = rootA D :=
  (auxProj_eq_rootA_iff D p).mpr hp

theorem auxLift_notMem_A {x : Fin (auxN D)} (hx : x ≠ rootA D) : auxLift D x ∉ D.A := by
  have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
  unfold auxLift
  simp only [hx0, ↓reduceDIte]
  exact (mem_nonPivotList_iff D _).mp (List.getElem_mem _)

theorem auxProj_auxLift {x : Fin (auxN D)} (hx : x ≠ rootA D) :
    auxProj D (auxLift D x) = x := by
  have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
  have hnotA := auxLift_notMem_A D hx
  unfold auxProj
  simp only [hnotA, ↓reduceDIte]
  unfold auxLift
  simp only [hx0, ↓reduceDIte]
  ext
  simp only [List.Nodup.idxOf_getElem (nonPivotList_nodup D)]
  omega

theorem auxLift_auxProj {v : Fin G.n} (hv : v ∉ D.A) :
    auxLift D (auxProj D v) = v := by
  unfold auxProj
  simp only [hv, ↓reduceDIte]
  unfold auxLift
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  exact List.getElem_idxOf _

theorem auxProj_inj_nonPivot {u v : Fin G.n} (hu : u ∉ D.A) (hv : v ∉ D.A)
    (heq : auxProj D u = auxProj D v) : u = v := by
  have := congrArg (auxLift D) heq
  rwa [auxLift_auxProj D hu, auxLift_auxProj D hv] at this

theorem auxProj_surj : Function.Surjective (auxProj D) := by
  intro x
  by_cases hx : x = rootA D
  · subst hx
    exact ⟨D.A_nonempty.choose, auxProj_of_mem_A D D.A_nonempty.choose_spec⟩
  · exact ⟨auxLift D x, auxProj_auxLift D hx⟩

theorem auxLift_inj_nonRoot {x y : Fin (auxN D)} (hx : x ≠ rootA D) (hy : y ≠ rootA D)
    (heq : auxLift D x = auxLift D y) : x = y := by
  have := congrArg (auxProj D) heq
  rwa [auxProj_auxLift D hx, auxProj_auxLift D hy] at this

/-- Predicate selecting radial edges that do not become positive self-loops at `rootA`. -/
noncomputable def keepAuxEdge (e : Fin G.m) : Bool :=
  isOuterRadial D cert e && !decide (G.u e ∈ D.A ∧ G.v e ∈ D.A)

/-- Duplicate-free list of original edge indices retained in the auxiliary graph. -/
noncomputable def auxEdgeList : List (Fin G.m) :=
  (List.finRange G.m).filter (keepAuxEdge D cert)

theorem auxEdgeList_nodup : (auxEdgeList D cert).Nodup :=
  (List.nodup_finRange G.m).filter _

theorem mem_auxEdgeList_iff (e : Fin G.m) :
    e ∈ auxEdgeList D cert ↔
      isOuterRadial D cert e = true ∧ ¬ (G.u e ∈ D.A ∧ G.v e ∈ D.A) := by
  simp only [auxEdgeList, List.mem_filter, List.mem_finRange, true_and, keepAuxEdge,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Original edge index in `G` corresponding to auxiliary edge `i`. -/
noncomputable def auxOrigEdge (i : Fin (auxEdgeList D cert).length) : Fin G.m :=
  (auxEdgeList D cert)[i.val]'i.isLt

theorem auxOrigEdge_inj : Function.Injective (auxOrigEdge D cert) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (auxEdgeList_nodup D cert)).mp hij)

theorem auxOrigEdge_radial (i : Fin (auxEdgeList D cert).length) :
    isOuterRadial D cert (auxOrigEdge D cert i) = true :=
  ((mem_auxEdgeList_iff D cert _).mp (List.getElem_mem i.isLt)).1

theorem auxOrigEdge_not_both_pivots (i : Fin (auxEdgeList D cert).length) :
    ¬ (G.u (auxOrigEdge D cert i) ∈ D.A ∧ G.v (auxOrigEdge D cert i) ∈ D.A) :=
  ((mem_auxEdgeList_iff D cert _).mp (List.getElem_mem i.isLt)).2

/-- Every owner-forest edge `e ∈ T.edges \ D.cutEdges` is retained in `auxEdgeList`. -/
theorem ownerForest_edge_mem_auxEdgeList {e : Fin G.m} (he : e ∈ T.edges \ D.cutEdges) :
    e ∈ auxEdgeList D cert := by
  rw [mem_auxEdgeList_iff]
  have hsame : D.owner (G.u e) = D.owner (G.v e) :=
    (D.owner_eq_iff (G.u e) (G.v e)).mpr (reachableIn_of_edge he (Or.inl ⟨rfl, rfl⟩))
  refine ⟨isOuterRadial_of_intraowner D cert hsame, ?_⟩
  rintro ⟨huA, hvA⟩
  have hne : G.u e ≠ G.v e := T.no_loop (Finset.mem_sdiff.mp he).1
  rw [D.owner_self_of_mem_A _ huA, D.owner_self_of_mem_A _ hvA] at hsame
  exact hne hsame

/-- Auxiliary edge index corresponding to any edge `e ∈ auxEdgeList D cert`. -/
noncomputable def auxEdgeIdx (e : Fin G.m) (he : e ∈ auxEdgeList D cert) :
    Fin (auxEdgeList D cert).length :=
  ⟨(auxEdgeList D cert).idxOf e, List.idxOf_lt_length_iff.mpr he⟩

@[simp] theorem auxOrigEdge_auxEdgeIdx (e : Fin G.m) (he : e ∈ auxEdgeList D cert) :
    auxOrigEdge D cert (auxEdgeIdx D cert e he) = e :=
  List.getElem_idxOf _

/-- Underlying `Multigraph` of the auxiliary graph (Section 7.2): pivots identified to `rootA`,
radial edges kept with auxiliary weight `w'_e = w(e) + d_e`. -/
noncomputable def auxMultigraph : Multigraph where
  n := auxN D
  m := (auxEdgeList D cert).length
  u := fun i => auxProj D (G.u (auxOrigEdge D cert i))
  v := fun i => auxProj D (G.v (auxOrigEdge D cert i))
  w := fun i => G.w (auxOrigEdge D cert i) + dEdge D cert (auxOrigEdge D cert i)
  w_nonneg := fun i =>
    add_nonneg (G.w_nonneg (auxOrigEdge D cert i)) (dEdge_nonneg D cert (auxOrigEdge D cert i))
  adj := fun x =>
    (List.finRange (auxEdgeList D cert).length).filter fun i =>
      decide (auxProj D (G.u (auxOrigEdge D cert i)) = x ∨
        auxProj D (G.v (auxOrigEdge D cert i)) = x)
  adj_mem := fun x i => by simp
  adj_nodup := fun x => (List.nodup_finRange _).filter _
  adj_sum_len := by
    have hcount : ∀ x : Fin (auxN D),
        ((List.finRange (auxEdgeList D cert).length).filter fun i =>
          decide (auxProj D (G.u (auxOrigEdge D cert i)) = x ∨
            auxProj D (G.v (auxOrigEdge D cert i)) = x)).length =
        ∑ i : Fin (auxEdgeList D cert).length,
          if auxProj D (G.u (auxOrigEdge D cert i)) = x ∨
            auxProj D (G.v (auxOrigEdge D cert i)) = x then 1 else 0 := by
      intro x
      have hcard : ((List.finRange (auxEdgeList D cert).length).filter fun i =>
          decide (auxProj D (G.u (auxOrigEdge D cert i)) = x ∨
            auxProj D (G.v (auxOrigEdge D cert i)) = x)).length =
          (Finset.univ.filter fun i : Fin (auxEdgeList D cert).length =>
            auxProj D (G.u (auxOrigEdge D cert i)) = x ∨
              auxProj D (G.v (auxOrigEdge D cert i)) = x).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext i; simp
      rw [hcard, Finset.card_filter]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    calc ∑ i : Fin (auxEdgeList D cert).length, ∑ x : Fin (auxN D),
            (if auxProj D (G.u (auxOrigEdge D cert i)) = x ∨
              auxProj D (G.v (auxOrigEdge D cert i)) = x then 1 else 0)
        ≤ ∑ _i : Fin (auxEdgeList D cert).length, 2 := by
          apply Finset.sum_le_sum; intro i _
          calc ∑ x : Fin (auxN D),
                (if auxProj D (G.u (auxOrigEdge D cert i)) = x ∨
                  auxProj D (G.v (auxOrigEdge D cert i)) = x then 1 else 0)
              ≤ ∑ x : Fin (auxN D),
                  ((if auxProj D (G.u (auxOrigEdge D cert i)) = x then 1 else 0) +
                   (if auxProj D (G.v (auxOrigEdge D cert i)) = x then 1 else 0)) := by
                apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
            _ = 2 := by
                rw [Finset.sum_add_distrib]
                simp [Finset.sum_ite_eq, Finset.mem_univ]
      _ = 2 * (auxEdgeList D cert).length := by simp [mul_comm]

theorem auxMultigraph_m_le : (auxMultigraph D cert).m ≤ G.m := by
  change (auxEdgeList D cert).length ≤ G.m
  calc (auxEdgeList D cert).length
      ≤ (List.finRange G.m).length := List.length_filter_le _ _
    _ = G.m := List.length_finRange

theorem auxMultigraph_w_pos (i : Fin (auxMultigraph D cert).m) :
    0 < (auxMultigraph D cert).w i := by
  have h1 := G.w_pos (auxOrigEdge D cert i)
  have h2 := dEdge_nonneg D cert (auxOrigEdge D cert i)
  change 0 < G.w (auxOrigEdge D cert i) + dEdge D cert (auxOrigEdge D cert i)
  linarith

/-- Retained owner-spoke edge set in `auxMultigraph D cert`. -/
noncomputable def auxTreeEdgeSet : Finset (Fin (auxMultigraph D cert).m) :=
  Finset.univ.filter fun i => auxOrigEdge D cert i ∈ T.edges \ D.cutEdges

/-- Project any walk using only `T.edges \ D.cutEdges` into `auxMultigraph D cert`. -/
noncomputable def projectOwnerWalk :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y),
      WalkUsesOnly (T.edges \ D.cutEdges) p →
      (auxMultigraph D cert).Walk (auxProj D x) (auxProj D y)
  | _, _, .nil x, _ => @Multigraph.Walk.nil (auxMultigraph D cert) (auxProj D x)
  | x, _, @Multigraph.Walk.cons _ _ y _ e hstep rest, hp =>
    let he : e ∈ T.edges \ D.cutEdges := hp.1
    let hrest : WalkUsesOnly (T.edges \ D.cutEdges) rest := hp.2
    let idx := auxEdgeIdx D cert e (ownerForest_edge_mem_auxEdgeList D cert he)
    have heq : auxOrigEdge D cert idx = e := auxOrigEdge_auxEdgeIdx D cert e _
    have hstep' : (auxMultigraph D cert).EdgeStep (auxProj D x) (auxProj D y) idx := by
      change (auxProj D (G.u (auxOrigEdge D cert idx)) = auxProj D x ∧
          auxProj D (G.v (auxOrigEdge D cert idx)) = auxProj D y) ∨
        (auxProj D (G.u (auxOrigEdge D cert idx)) = auxProj D y ∧
          auxProj D (G.v (auxOrigEdge D cert idx)) = auxProj D x)
      rw [heq]
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    @Multigraph.Walk.cons (auxMultigraph D cert) _ _ _ idx hstep'
      (projectOwnerWalk rest hrest)

theorem projectOwnerWalk_usesOnly :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y) (hp : WalkUsesOnly (T.edges \ D.cutEdges) p),
      WalkUsesOnly (auxTreeEdgeSet D cert) (projectOwnerWalk D cert p hp)
  | _, _, .nil _, _ => trivial
  | _, _, .cons e _ rest, hp => by
    refine ⟨?_, projectOwnerWalk_usesOnly rest hp.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1⟩

theorem projectOwnerWalk_len :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y) (hp : WalkUsesOnly (T.edges \ D.cutEdges) p),
      (projectOwnerWalk D cert p hp).len = p.len
  | _, _, .nil _, _ => rfl
  | _, _, .cons e _ rest, hp => by
    have hsame : D.owner (G.u e) = D.owner (G.v e) :=
      (D.owner_eq_iff (G.u e) (G.v e)).mpr (reachableIn_of_edge hp.1 (Or.inl ⟨rfl, rfl⟩))
    have hd0 : dEdge D cert e = 0 := dEdge_eq_zero_of_intraowner D cert hsame
    change G.w (auxOrigEdge D cert (auxEdgeIdx D cert e _)) +
        dEdge D cert (auxOrigEdge D cert (auxEdgeIdx D cert e _)) +
        (projectOwnerWalk D cert rest hp.2).len = G.w e + rest.len
    rw [auxOrigEdge_auxEdgeIdx, hd0, add_zero, projectOwnerWalk_len rest hp.2]

theorem projectOwnerWalk_maxEdge :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y) (hp : WalkUsesOnly (T.edges \ D.cutEdges) p),
      (projectOwnerWalk D cert p hp).maxEdge = p.maxEdge
  | _, _, .nil _, _ => rfl
  | _, _, .cons e _ rest, hp => by
    have hsame : D.owner (G.u e) = D.owner (G.v e) :=
      (D.owner_eq_iff (G.u e) (G.v e)).mpr (reachableIn_of_edge hp.1 (Or.inl ⟨rfl, rfl⟩))
    have hd0 : dEdge D cert e = 0 := dEdge_eq_zero_of_intraowner D cert hsame
    change max (G.w (auxOrigEdge D cert (auxEdgeIdx D cert e _)) +
        dEdge D cert (auxOrigEdge D cert (auxEdgeIdx D cert e _)))
        (projectOwnerWalk D cert rest hp.2).maxEdge = max (G.w e) rest.maxEdge
    rw [auxOrigEdge_auxEdgeIdx, hd0, add_zero, projectOwnerWalk_maxEdge rest hp.2]

theorem projectOwnerWalk_support :
    ∀ {x y : Fin G.n} (p : G.toMultigraph.Walk x y) (hp : WalkUsesOnly (T.edges \ D.cutEdges) p),
      (projectOwnerWalk D cert p hp).support = p.support.map (auxProj D)
  | _, _, .nil _, _ => rfl
  | x, _, .cons _ _ rest, hp => by
    change auxProj D x :: (projectOwnerWalk D cert rest hp.2).support =
      auxProj D x :: rest.support.map (auxProj D)
    rw [projectOwnerWalk_support rest hp.2]

/-- Every vertex in `auxMultigraph D cert` is connected to `rootA D` using only `auxTreeEdgeSet`. -/
theorem auxTreeEdgeSet_connected :
    ∀ x y : Fin (auxMultigraph D cert).n,
      ReachableIn (auxMultigraph D cert) (auxTreeEdgeSet D cert) x y := by
  have htoRoot : ∀ x : Fin (auxN D),
      ReachableIn (auxMultigraph D cert) (auxTreeEdgeSet D cert) x (rootA D) := by
    intro x
    obtain ⟨v, rfl⟩ := auxProj_surj D x
    obtain ⟨p, hp⟩ := D.owner_reachable v
    have hr := auxProj_of_mem_A D (D.owner_mem_A v)
    rw [← hr]
    exact ⟨projectOwnerWalk D cert p hp, projectOwnerWalk_usesOnly D cert p hp⟩
  intro x y
  exact reachableIn_trans (htoRoot x) (reachableIn_symm (htoRoot y))

/-- The auxiliary graph as a `PosGraph` (connected, `n ≥ 1`, strictly positive weights). -/
noncomputable def auxGraph : PosGraph where
  toMultigraph := auxMultigraph D cert
  n_pos := auxN_pos D
  w_pos := auxMultigraph_w_pos D cert
  connected := fun x y =>
    let ⟨p, _⟩ := auxTreeEdgeSet_connected D cert x y
    ⟨p⟩

/-- Cardinality of `auxTreeEdgeSet` equals `auxN D - 1`. -/
theorem auxTreeEdgeSet_card : (auxTreeEdgeSet D cert).card + 1 = auxN D := by
  have hf : IsForest G.toMultigraph (T.edges \ D.cutEdges) := fun e he hr =>
    T.acyclic e (Finset.mem_sdiff.mp he).1
      (reachableIn_mono (Finset.erase_subset_erase e Finset.sdiff_subset) hr)
  have hfor := (isForest_iff_numComponents_add_card G.toMultigraph (T.edges \ D.cutEdges)).mp hf
  have hnum : numComponents G.toMultigraph (T.edges \ D.cutEdges) = D.A.card := by
    unfold numComponents
    have heq : Quotient (reachableSetoid G.toMultigraph (T.edges \ D.cutEdges)) ≃
        { p : Fin G.n // p ∈ D.A } :=
      { toFun := Quotient.lift (fun v => ⟨D.owner v, D.owner_mem_A v⟩) (fun a c h =>
          Subtype.ext ((D.owner_eq_iff a c).mpr h))
        invFun := fun p => Quotient.mk _ p.1
        left_inv := fun q => Quotient.inductionOn q fun v =>
          Quotient.sound (reachableIn_symm (D.owner_reachable v))
        right_inv := fun p => Subtype.ext (D.owner_self_of_mem_A p.1 p.2) }
    rw [Fintype.card_congr heq, Fintype.card_coe]
  let f : Fin (auxMultigraph D cert).m → Fin G.m := auxOrigEdge D cert
  have hfinj : Function.Injective f := auxOrigEdge_inj D cert
  have himg : (auxTreeEdgeSet D cert).image f = T.edges \ D.cutEdges := by
    ext e
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro he
      refine ⟨auxEdgeIdx D cert e (ownerForest_edge_mem_auxEdgeList D cert he), ?_,
        auxOrigEdge_auxEdgeIdx D cert e _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩
  have hcard_eq : (auxTreeEdgeSet D cert).card = (T.edges \ D.cutEdges).card := by
    rw [← himg, Finset.card_image_of_injective _ hfinj]
  have hnp := nonPivotList_length_add_card D
  dsimp only [auxN]
  omega

/-- The retained owner-spoke spanning tree `T'` of `auxGraph D cert`. -/
noncomputable def auxMST : SpanningTree (auxGraph D cert).toMultigraph :=
  SpanningTree.ofConnectedCard (auxTreeEdgeSet D cert) (auxN_pos D)
    (auxTreeEdgeSet_connected D cert) (auxTreeEdgeSet_card D cert)

/-- Helper: `treePath T v (D.owner v)` uses only `T.edges \ D.cutEdges`. -/
theorem owner_treePath_usesOnly (v : Fin G.n) :
    WalkUsesOnly (T.edges \ D.cutEdges) (treePath T v (D.owner v)) := by
  obtain ⟨w, hw⟩ := D.owner_reachable v
  rw [walkUsesOnly_iff_mem_edgeList]
  intro e he
  have hew := treePath_edgeList_subset_of_walk T w (walkUsesOnly_mono Finset.sdiff_subset hw) he
  exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw e hew

/-- Helper: every vertex on `treePath T v (D.owner v)` except `D.owner v` is not in `D.A`. -/
theorem owner_treePath_notMem_A (v : Fin G.n) :
    ∀ z ∈ (treePath T v (D.owner v)).support, z ≠ D.owner v → z ∉ D.A := by
  intro z hz hzp hzA
  have hsp := treePath_split T hz
  have hown := owner_treePath_usesOnly D v
  rw [← hsp, walkUsesOnly_append] at hown
  have heq : D.owner z = D.owner (D.owner v) :=
    (D.owner_eq_iff z (D.owner v)).mpr ⟨treePath T z (D.owner v), hown.2⟩
  rw [D.owner_self_of_mem_A z hzA, D.owner_self_of_mem_A _ (D.owner_mem_A v)] at heq
  exact hzp heq

/-- The unique tree path in `auxMST` from `auxProj D v` to `rootA D` is the projection of
`treePath T v (D.owner v)`. -/
theorem auxMST_treePath_to_root (v : Fin G.n) :
    let pv : Fin (auxGraph D cert).n := auxProj D v
    let po : Fin (auxGraph D cert).n := auxProj D (D.owner v)
    let rA : Fin (auxGraph D cert).n := rootA D
    let w : (auxGraph D cert).toMultigraph.Walk pv po :=
      projectOwnerWalk D cert (treePath T v (D.owner v)) (owner_treePath_usesOnly D v)
    treePath (auxMST D cert) pv rA =
      walkCast (H := (auxGraph D cert).toMultigraph) rfl
        (show po = rA from auxProj_of_mem_A D (D.owner_mem_A v)) w := by
  intro pv po rA w
  symm
  apply treePath_unique (auxMST D cert)
  · rw [walkCast_support (H := (auxGraph D cert).toMultigraph)]
    change (projectOwnerWalk D cert (treePath T v (D.owner v))
        (owner_treePath_usesOnly D v)).support.Nodup
    rw [projectOwnerWalk_support]
    have hnd := treePath_nodup T v (D.owner v)
    change ((treePath T v (D.owner v)).support.map (auxProj D)).Nodup
    rw [List.nodup_map_iff_inj_on hnd]
    intro x hx y hy heq
    by_cases hxp : x = D.owner v
    · by_cases hyp : y = D.owner v
      · exact hxp.trans hyp.symm
      · exfalso
        have h1 : auxProj D x = rootA D := hxp ▸ auxProj_of_mem_A D (D.owner_mem_A v)
        rw [h1] at heq
        exact owner_treePath_notMem_A D v y hy hyp ((auxProj_eq_rootA_iff D y).mp heq.symm)
    · by_cases hyp : y = D.owner v
      · exfalso
        have h2 : auxProj D y = rootA D := hyp ▸ auxProj_of_mem_A D (D.owner_mem_A v)
        rw [h2] at heq
        exact owner_treePath_notMem_A D v x hx hxp ((auxProj_eq_rootA_iff D x).mp heq)
      · exact auxProj_inj_nonPivot D (owner_treePath_notMem_A D v x hx hxp)
          (owner_treePath_notMem_A D v y hy hyp) heq
  · rw [walkCast_usesOnly (H := (auxGraph D cert).toMultigraph)]
    exact projectOwnerWalk_usesOnly D cert _ _

/-- **Root distance in `T'`**: `D_{T'}(auxProj v, rootA) = R_v`. -/
theorem auxMST_D_T_root (v : Fin G.n) :
    D_T (auxMST D cert) (auxProj D v) (rootA D) = D.R v := by
  let pv : Fin (auxGraph D cert).n := auxProj D v
  let po : Fin (auxGraph D cert).n := auxProj D (D.owner v)
  let rA : Fin (auxGraph D cert).n := rootA D
  let w : (auxGraph D cert).toMultigraph.Walk pv po :=
    projectOwnerWalk D cert (treePath T v (D.owner v)) (owner_treePath_usesOnly D v)
  have htp : treePath (auxMST D cert) pv rA =
      walkCast (H := (auxGraph D cert).toMultigraph) rfl
        (show po = rA from auxProj_of_mem_A D (D.owner_mem_A v)) w :=
    auxMST_treePath_to_root D cert v
  change (treePath (auxMST D cert) pv rA).len = D.R v
  rw [htp, walkCast_len (H := (auxGraph D cert).toMultigraph)]
  exact (projectOwnerWalk_len D cert (treePath T v (D.owner v)) (owner_treePath_usesOnly D v)).trans (D.R_eq v).symm

/-- **Root bottleneck in `T'`**: `b_{T'}(auxProj v, rootA) = r_v`. -/
theorem auxMST_b_T_root (v : Fin G.n) :
    b_T (auxMST D cert) (auxProj D v) (rootA D) = D.r v := by
  let pv : Fin (auxGraph D cert).n := auxProj D v
  let po : Fin (auxGraph D cert).n := auxProj D (D.owner v)
  let rA : Fin (auxGraph D cert).n := rootA D
  let w : (auxGraph D cert).toMultigraph.Walk pv po :=
    projectOwnerWalk D cert (treePath T v (D.owner v)) (owner_treePath_usesOnly D v)
  have htp : treePath (auxMST D cert) pv rA =
      walkCast (H := (auxGraph D cert).toMultigraph) rfl
        (show po = rA from auxProj_of_mem_A D (D.owner_mem_A v)) w :=
    auxMST_treePath_to_root D cert v
  change (treePath (auxMST D cert) pv rA).maxEdge = D.r v
  rw [htp, walkCast_maxEdge (H := (auxGraph D cert).toMultigraph)]
  exact (projectOwnerWalk_maxEdge D cert (treePath T v (D.owner v)) (owner_treePath_usesOnly D v)).trans (D.r_eq v).symm

/-- **Lemma 7.2 (`lem:coordinate`), MST assertion**: The retained owner-spoke tree `T' = auxMST`
is a minimum spanning tree of `auxGraph D cert`. -/
theorem auxMST_isMST (hmst : T.IsMST) : (auxMST D cert).IsMST := by
  apply isMST_of_cycle_property (auxN_pos D) (auxMST D cert)
  intro i
  set e := auxOrigEdge D cert i
  have hw_ge : G.w e ≤ (auxGraph D cert).w i := by
    change G.w e ≤ G.w e + dEdge D cert e
    linarith [dEdge_nonneg D cert e]
  by_cases hsame : D.owner (G.u e) = D.owner (G.v e)
  · obtain ⟨w, hw⟩ := (D.owner_eq_iff (G.u e) (G.v e)).mp hsame
    have htp_own : WalkUsesOnly (T.edges \ D.cutEdges) (treePath T (G.u e) (G.v e)) := by
      rw [walkUsesOnly_iff_mem_edgeList]
      intro f hf
      have hfw := treePath_edgeList_subset_of_walk T w (walkUsesOnly_mono Finset.sdiff_subset hw) hf
      exact (walkUsesOnly_iff_mem_edgeList _ w).mp hw f hfw
    let p' := projectOwnerWalk D cert (treePath T (G.u e) (G.v e)) htp_own
    have hp'_u : WalkUsesOnly (auxMST D cert).edges p' :=
      projectOwnerWalk_usesOnly D cert _ htp_own
    have hpath : p'.toPath.1 =
        treePath (auxMST D cert) ((auxGraph D cert).u i) ((auxGraph D cert).v i) :=
      treePath_unique (auxMST D cert) p'.toPath.1 p'.toPath.2.1 (walkUsesOnly_toPath p' hp'_u)
    have hbt_le : b_T (auxMST D cert) ((auxGraph D cert).u i) ((auxGraph D cert).v i) ≤
        b_T T (G.u e) (G.v e) := by
      calc b_T (auxMST D cert) ((auxGraph D cert).u i) ((auxGraph D cert).v i)
          = p'.toPath.1.maxEdge := by rw [hpath]; rfl
        _ ≤ p'.maxEdge := walk_maxEdge_toPath_le p'
        _ = b_T T (G.u e) (G.v e) := projectOwnerWalk_maxEdge D cert _ htp_own
    exact hbt_le.trans ((mst_bottleneck_le_edge hmst (Or.inl ⟨rfl, rfl⟩)).trans hw_ge)
  · have ⟨hru, hrv, _⟩ := D.intercell_bounds hmst (Or.inl ⟨rfl, rfl⟩) hsame
    let rA : Fin (auxGraph D cert).n := rootA D
    have htri := b_T_triangle (auxMST D cert) ((auxGraph D cert).u i) rA ((auxGraph D cert).v i)
    have h1 : b_T (auxMST D cert) ((auxGraph D cert).u i) rA = D.r (G.u e) :=
      auxMST_b_T_root D cert (G.u e)
    have h2 : b_T (auxMST D cert) rA ((auxGraph D cert).v i) = D.r (G.v e) := by
      rw [b_T_comm (auxMST D cert) rA ((auxGraph D cert).v i)]
      exact auxMST_b_T_root D cert (G.v e)
    rw [h1, h2] at htri
    exact htri.trans ((max_le hru hrv).trans hw_ge)

/-- Auxiliary distance `J_aux x = d_{w'}(x, rootA)` for vertices `x` of `auxGraph`. -/
noncomputable def J_aux (x : Fin (auxGraph D cert).n) : ℝ :=
  ((auxGraph D cert).toMultigraph.dist_eq_coe_of_reachable
    ((auxGraph D cert).connected x (rootA D))).choose

theorem auxGraph_dist_root_eq_J_aux (x : Fin (auxGraph D cert).n) :
    (auxGraph D cert).toMultigraph.dist x (rootA D) = (J_aux D cert x : WithTop ℝ) :=
  ((auxGraph D cert).toMultigraph.dist_eq_coe_of_reachable
    ((auxGraph D cert).connected x (rootA D))).choose_spec.1

theorem J_aux_nonneg (x : Fin (auxGraph D cert).n) : 0 ≤ J_aux D cert x :=
  ((auxGraph D cert).toMultigraph.dist_eq_coe_of_reachable
    ((auxGraph D cert).connected x (rootA D))).choose_spec.2.1

theorem J_aux_exists_geodesic (x : Fin (auxGraph D cert).n) :
    ∃ p : (auxGraph D cert).toMultigraph.Walk x (rootA D), p.len = J_aux D cert x :=
  ((auxGraph D cert).toMultigraph.dist_eq_coe_of_reachable
    ((auxGraph D cert).connected x (rootA D))).choose_spec.2.2.1

theorem J_aux_le_walk {x : Fin (auxGraph D cert).n}
    (p : (auxGraph D cert).toMultigraph.Walk x (rootA D)) :
    J_aux D cert x ≤ p.len :=
  ((auxGraph D cert).toMultigraph.dist_eq_coe_of_reachable
    ((auxGraph D cert).connected x (rootA D))).choose_spec.2.2.2 p

theorem J_aux_rootA : J_aux D cert (rootA D) = 0 := by
  have h1 := J_aux_nonneg D cert (rootA D)
  have h2 := J_aux_le_walk D cert (@Multigraph.Walk.nil (auxGraph D cert).toMultigraph (rootA D))
  simp [Multigraph.Walk.len] at h2
  linarith

/-- The owner coordinate `J v = d_{w'}(auxProj v, rootA)` on original vertices `v : Fin G.n`
(Section 7.2). -/
noncomputable def J (v : Fin G.n) : ℝ := J_aux D cert (auxProj D v)

theorem J_eq_zero_of_mem_A {p : Fin G.n} (hp : p ∈ D.A) : J D cert p = 0 := by
  unfold J; rw [auxProj_of_mem_A D hp]; exact J_aux_rootA D cert

/-- Unfolding any auxiliary walk from `auxProj D v` to `rootA D` yields a physical walk in `G`
from `v` to `D.owner v` of no greater length (Lemma 7.2). -/
theorem unfoldAuxWalk_to_owner {x y : Fin (auxGraph D cert).n}
    (p : (auxGraph D cert).toMultigraph.Walk x y) (hy : y = rootA D)
    (v : Fin G.n) (hv : auxProj D v = x) :
    ∃ w : G.toMultigraph.Walk v (D.owner v), w.len ≤ p.len := by
  induction p generalizing v with
  | nil z =>
    have hvA : v ∈ D.A := (auxProj_eq_rootA_iff D v).mp (hv.trans hy)
    refine ⟨walkCast rfl (D.owner_self_of_mem_A v hvA).symm (.nil v), ?_⟩
    rw [walkCast_len]; rfl
  | @cons x₀ y₀ z₀ i hstep rest ih =>
    by_cases hvA : v ∈ D.A
    · refine ⟨walkCast rfl (D.owner_self_of_mem_A v hvA).symm (.nil v), ?_⟩
      rw [walkCast_len]
      exact (Multigraph.Walk.cons i hstep rest).len_nonneg
    · set e := auxOrigEdge D cert i
      obtain ⟨v', hv'_proj, hstepG⟩ :
          ∃ v' : Fin G.n, auxProj D v' = y₀ ∧ G.toMultigraph.EdgeStep v v' e := by
        rcases hstep with ⟨hu, hvy⟩ | ⟨huy, hvv⟩
        · have hu_notA : G.u e ∉ D.A := fun huA =>
            hvA ((auxProj_eq_rootA_iff D v).mp
              (hv.trans (hu.symm.trans (auxProj_of_mem_A D huA))))
          have hueq : G.u e = v := auxProj_inj_nonPivot D hu_notA hvA (hu.trans hv.symm)
          exact ⟨G.v e, hvy, Or.inl ⟨hueq, rfl⟩⟩
        · have hv_notA : G.v e ∉ D.A := fun hvA' =>
            hvA ((auxProj_eq_rootA_iff D v).mp
              (hv.trans (hvv.symm.trans (auxProj_of_mem_A D hvA'))))
          have hveq : G.v e = v := auxProj_inj_nonPivot D hv_notA hvA (hvv.trans hv.symm)
          exact ⟨G.u e, huy, Or.inr ⟨rfl, hveq⟩⟩
      obtain ⟨w_rest, hw_rest⟩ := ih hy v' hv'_proj
      obtain ⟨w_piv, hw_piv⟩ :=
        dEdge_certifies_physical_walk_step D cert (G.toMultigraph.edgeStep_symm hstepG)
      refine ⟨(Multigraph.Walk.cons e hstepG w_rest).append w_piv, ?_⟩
      rw [Multigraph.Walk.len_append]
      change G.w e + w_rest.len + w_piv.len ≤ (G.w e + dEdge D cert e) + rest.len
      linarith

/-- **Lemma 7.2 (`lem:coordinate`), Physical unfolding**: `J v` upper-bounds the length of a
physical walk in `G` from `v` to `D.owner v`, so `G.dist v (D.owner v) ≤ J v`. -/
theorem J_bounds_physical_walk (v : Fin G.n) :
    ∃ w : G.toMultigraph.Walk v (D.owner v), w.len ≤ J D cert v := by
  obtain ⟨p, hp⟩ := J_aux_exists_geodesic D cert (auxProj D v)
  obtain ⟨w, hw⟩ := unfoldAuxWalk_to_owner D cert p rfl v rfl
  exact ⟨w, hw.trans (le_of_eq hp)⟩

theorem J_bounds_physical_dist (v : Fin G.n) :
    G.toMultigraph.dist v (D.owner v) ≤ (J D cert v : WithTop ℝ) := by
  obtain ⟨w, hw⟩ := J_bounds_physical_walk D cert v
  exact (G.toMultigraph.dist_le_walk w).trans (WithTop.coe_le_coe.mpr hw)

/-- **Lemma 7.2 (`lem:coordinate`), Sandwich bound**:
`D.r v ≤ J v ≤ D.R v ≤ D.h * D.r v`. -/
theorem J_sandwich (hmst : T.IsMST) (v : Fin G.n) :
    D.r v ≤ J D cert v ∧ J D cert v ≤ D.R v ∧ D.R v ≤ (D.h : ℝ) * D.r v := by
  refine ⟨?_, ?_, D.R_le_h_mul_r v⟩
  · obtain ⟨w, hw⟩ := J_bounds_physical_walk D cert v
    rw [D.r_eq]
    exact (mst_bottleneck_le hmst w).trans (w.maxEdge_le_len.trans hw)
  · have hle := J_aux_le_walk D cert (treePath (auxMST D cert) (auxProj D v) (rootA D))
    change J D cert v ≤ D_T (auxMST D cert) (auxProj D v) (rootA D) at hle
    rwa [auxMST_D_T_root D cert v] at hle

/-- **Lemma 7.2 (`lem:coordinate`), Lipschitz bound**: on every radial edge `e` connecting
`x` and `y`, `|J x - J y| ≤ (3 / 2) * G.w e`. -/
theorem J_lipschitz_radial {x y : Fin G.n} {e : Fin G.m}
    (hstep : G.toMultigraph.EdgeStep x y e) (hrad : isOuterRadial D cert e = true) :
    |J D cert x - J D cert y| ≤ (3 / 2 : ℝ) * G.w e := by
  by_cases hboth : G.u e ∈ D.A ∧ G.v e ∈ D.A
  · have hxA : x ∈ D.A := by rcases hstep with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hboth.1; exact hboth.2
    have hyA : y ∈ D.A := by rcases hstep with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hboth.2; exact hboth.1
    rw [J_eq_zero_of_mem_A D cert hxA, J_eq_zero_of_mem_A D cert hyA, sub_self, abs_zero]
    linarith [G.w_pos e]
  · have hmem : e ∈ auxEdgeList D cert := (mem_auxEdgeList_iff D cert e).mpr ⟨hrad, hboth⟩
    let i := auxEdgeIdx D cert e hmem
    have hstepA : (auxGraph D cert).toMultigraph.EdgeStep (auxProj D x) (auxProj D y) i := by
      change (auxProj D (G.u (auxOrigEdge D cert i)) = auxProj D x ∧
          auxProj D (G.v (auxOrigEdge D cert i)) = auxProj D y) ∨
        (auxProj D (G.u (auxOrigEdge D cert i)) = auxProj D y ∧
          auxProj D (G.v (auxOrigEdge D cert i)) = auxProj D x)
      rw [auxOrigEdge_auxEdgeIdx]
      rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hw' : (auxGraph D cert).w i = G.w e + dEdge D cert e := by
      change G.w (auxOrigEdge D cert i) + dEdge D cert (auxOrigEdge D cert i) = _
      rw [auxOrigEdge_auxEdgeIdx]
    have hw'_le : (auxGraph D cert).w i ≤ (3 / 2 : ℝ) * G.w e := by
      have hd := two_mul_dEdge_le_of_radial D cert hrad
      linarith
    let px : Fin (auxGraph D cert).n := auxProj D x
    let py : Fin (auxGraph D cert).n := auxProj D y
    let rA : Fin (auxGraph D cert).n := rootA D
    have hxy : J D cert x ≤ J D cert y + (auxGraph D cert).w i := by
      have htri := (auxGraph D cert).toMultigraph.dist_le_add_edge
        (s := rA) ((auxGraph D cert).toMultigraph.edgeStep_symm hstepA)
      rw [(auxGraph D cert).toMultigraph.dist_comm rA px,
        (auxGraph D cert).toMultigraph.dist_comm rA py,
        auxGraph_dist_root_eq_J_aux D cert px,
        auxGraph_dist_root_eq_J_aux D cert py, ← WithTop.coe_add] at htri
      exact WithTop.coe_le_coe.mp htri
    have hyx : J D cert y ≤ J D cert x + (auxGraph D cert).w i := by
      have htri := (auxGraph D cert).toMultigraph.dist_le_add_edge (s := rA) hstepA
      rw [(auxGraph D cert).toMultigraph.dist_comm rA px,
        (auxGraph D cert).toMultigraph.dist_comm rA py,
        auxGraph_dist_root_eq_J_aux D cert px,
        auxGraph_dist_root_eq_J_aux D cert py, ← WithTop.coe_add] at htri
      exact WithTop.coe_le_coe.mp htri
    rw [abs_le]
    constructor <;> linarith

/-- Auxiliary-vertex version of the sandwich bound: for every `x : Fin (auxGraph D cert).n`,
`b_{T'}(x, rootA) ≤ J_aux x ≤ D_{T'}(x, rootA) ≤ D.h * b_{T'}(x, rootA)`. -/
theorem J_aux_sandwich (hmst : T.IsMST) (x : Fin (auxGraph D cert).n) :
    b_T (auxMST D cert) x (rootA D) ≤ J_aux D cert x ∧
    J_aux D cert x ≤ D_T (auxMST D cert) x (rootA D) ∧
    D_T (auxMST D cert) x (rootA D) ≤ (D.h : ℝ) * b_T (auxMST D cert) x (rootA D) := by
  obtain ⟨v, rfl⟩ := auxProj_surj D x
  rw [auxMST_b_T_root D cert v, auxMST_D_T_root D cert v]
  exact J_sandwich D cert hmst v

end AuxiliaryGraphAndCoordinate

end SSSP.Auxiliary
