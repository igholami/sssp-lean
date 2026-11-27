import SSSP.Local.CachedSubstitution
import SSSP.Local.LocalConstructionWithStoredSmall

/-! # Lemma 5.15 (`lem:substitution`): `substituteAtoms` and its cost bound. -/

set_option autoImplicit false

namespace SSSP.Local

open SSSP.Model SSSP.Primitives SSSP.Evaluation

section Substitution

/-- Execute `constructLocalWithStoredSmall` + `capLocalHierarchy` across a list of atom parts, accumulating
their exact deterministic `Comp` cost. -/
private noncomputable def runAtomCapsAux {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) :
    List { p : Fin PH.numParts // PH.isAtom p = true } → Comp Unit
  | [] => Comp.pure ()
  | ap :: rest =>
    Comp.bind (constructLocalWithStoredSmall (PH.atom ap.1 ap.2).graph) fun res =>
      Comp.bind (capLocalHierarchy (PH.atom ap.1 ap.2) res) fun _ =>
        runAtomCapsAux PH rest

private theorem runAtomCapsAux_cost {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (l : List { p : Fin PH.numParts // PH.isAtom p = true }) :
    (runAtomCapsAux PH l).cost =
      (l.map fun ap =>
        let r := constructLocalWithStoredSmall (PH.atom ap.1 ap.2).graph
        r.cost + (capLocalHierarchy (PH.atom ap.1 ap.2) r.val).cost).sum := by
  induction l with
  | nil => simp [runAtomCapsAux]
  | cons ap rest ih =>
    simp only [runAtomCapsAux, Comp.bind_cost', List.map_cons, List.sum_cons, ih]
    omega

/-- **Lemma 5.15 (`lem:substitution`)**: Substitute the capped local hierarchy for every
replaceable atom in `PH : PartitionHierarchy D`. -/
noncomputable def substituteAtoms {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) : Comp (SubstitutedHierarchy PH) :=
  substituteAtomsUsing PH constructLocalWithStoredSmall

/-- Explicit absolute constant for Lemma 5.15 (`lem:substitution`). -/
def C_sub : ℝ := C_loc + 800

/-- **Lemma 5.15 (`lem:substitution`) cost bound**: If every replaceable atom has `< b` states
(`b ≥ 1`), then `substituteAtoms PH` runs in deterministic cost
`O(m + N * (1 + log₂ log₂ (b + 4)))` with explicit constant `C_sub`. -/
theorem substituteAtoms_cost_le {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) {b : ℕ} (_hb : 1 ≤ b)
    (hatom_lt : ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true), (PH.atom p hp).graph.n < b) :
    ((substituteAtoms PH).cost : ℝ) ≤
      C_sub * ((D.M : ℝ) + (D.N : ℝ) * (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)))) := by
  classical
  set llb := 1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4))
  have hllb_ge2 : (2 : ℝ) ≤ llb := one_add_loglog_ge_two b
  have hll_mono : ∀ n : ℕ, n ≤ b →
      1 + Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ≤ llb := by
    intro n hn
    have hnR : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn
    have hlog1 : Real.logb 2 ((n : ℝ) + 4) ≤ Real.logb 2 ((b : ℝ) + 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hpos1 : 0 < Real.logb 2 ((n : ℝ) + 4) := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) + 4 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      have hge2 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
        calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
          _ ≤ Real.logb 2 ((n : ℝ) + 4) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h4
      linarith
    have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos1 hlog1
    dsimp only [llb]; linarith
  let atomParts : List { p : Fin PH.numParts // PH.isAtom p = true } :=
    (List.finRange PH.numParts).filterMap fun p =>
      if hp : PH.isAtom p = true then some ⟨p, hp⟩ else none
  have hatom_cost_each : ∀ ap : { p : Fin PH.numParts // PH.isAtom p = true },
      (((constructLocalWithStoredSmall (PH.atom ap.1 ap.2).graph).cost +
        (capLocalHierarchy (PH.atom ap.1 ap.2) (constructLocalWithStoredSmall (PH.atom ap.1 ap.2).graph).val).cost : ℕ) : ℝ) ≤
      (C_loc + 500) * (((PH.atom ap.1 ap.2).graph.m : ℝ) + ((PH.atom ap.1 ap.2).graph.n : ℝ) * llb) := by
    intro ap
    have h1 := constructLocalWithStoredSmall_cost_le (PH.atom ap.1 ap.2).graph
    have h2 := capLocalHierarchy_cost_le (PH.atom ap.1 ap.2) (constructLocalWithStoredSmall (PH.atom ap.1 ap.2).graph).val
    have h3 := hll_mono (PH.atom ap.1 ap.2).graph.n (le_of_lt (hatom_lt ap.1 ap.2))
    have hn0 : (0 : ℝ) ≤ ((PH.atom ap.1 ap.2).graph.n : ℝ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ ((PH.atom ap.1 ap.2).graph.m : ℝ) := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ C_loc := by unfold C_loc; norm_num
    have hmul : ((PH.atom ap.1 ap.2).graph.n : ℝ) *
        (1 + Real.logb 2 (Real.logb 2 (((PH.atom ap.1 ap.2).graph.n : ℝ) + 4))) ≤
        ((PH.atom ap.1 ap.2).graph.n : ℝ) * llb := mul_le_mul_of_nonneg_left h3 hn0
    push_cast
    nlinarith only [h1, h2, hmul, hn0, hm0, hC0, hllb_ge2]
  have hatomParts_nodup : atomParts.Nodup := by
    dsimp only [atomParts]
    refine List.Nodup.filterMap ?_ (List.nodup_finRange PH.numParts)
    intro a b c ha hb
    split_ifs at ha with hpa <;> cases ha
    split_ifs at hb with hpb <;> cases hb
    rfl
  have hsum_atoms : ((runAtomCapsAux PH atomParts).cost : ℝ) ≤
      (C_loc + 500) * ((D.M : ℝ) + (D.N : ℝ) * llb) := by
    rw [runAtomCapsAux_cost]
    have hsum_le : ∀ l : List { p : Fin PH.numParts // PH.isAtom p = true },
        ((l.map fun ap =>
          let r := constructLocalWithStoredSmall (PH.atom ap.1 ap.2).graph
          r.cost + (capLocalHierarchy (PH.atom ap.1 ap.2) r.val).cost).sum : ℝ) ≤
        (C_loc + 500) * (((l.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum : ℝ) +
          ((l.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum : ℝ) * llb) := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hhd := hatom_cost_each hd
        push_cast at hhd
        linarith
    have h1 := hsum_le atomParts
    have hm_sum : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum ≤ D.M := by
      have htoF : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum =
          ∑ ap ∈ atomParts.toFinset, (PH.atom ap.1 ap.2).graph.m :=
        (List.sum_toFinset _ hatomParts_nodup).symm
      rw [htoF]
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans PH.atom_edges_sum_le
    have hn_sum : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum ≤ D.N := by
      have htoF : (atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum =
          ∑ ap ∈ atomParts.toFinset, (PH.atom ap.1 ap.2).graph.n :=
        (List.sum_toFinset _ hatomParts_nodup).symm
      rw [htoF]
      have hall_le : ∑ ap : { p : Fin PH.numParts // PH.isAtom p = true }, (PH.atom ap.1 ap.2).graph.n ≤ D.N := by
        have hcard_eq : ∀ ap : { p : Fin PH.numParts // PH.isAtom p = true },
            (PH.atom ap.1 ap.2).graph.n = (Finset.univ.filter fun x : Fin D.N => PH.partOf x = ap.1).card := by
          intro ap
          rw [← Fintype.card_fin (PH.atom ap.1 ap.2).graph.n,
            ← Fintype.card_congr (PH.atomEquiv ap.1 ap.2), Fintype.card_subtype]
        simp_rw [hcard_eq]
        calc ∑ ap : { p : Fin PH.numParts // PH.isAtom p = true },
                (Finset.univ.filter fun x : Fin D.N => PH.partOf x = ap.1).card
            = ∑ p ∈ Finset.univ.filter (fun p : Fin PH.numParts => PH.isAtom p = true),
                (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card := by
              refine Finset.sum_bij (fun ap _ => ap.1)
                (fun ap _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ap.2⟩)
                (fun a _ b _ h => Subtype.ext h)
                (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ ≤ ∑ p : Fin PH.numParts, (Finset.univ.filter fun x : Fin D.N => PH.partOf x = p).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = D.N := by
              rw [← Finset.card_biUnion]
              · have : (Finset.univ : Finset (Fin PH.numParts)).biUnion
                  (fun p => Finset.univ.filter fun x : Fin D.N => PH.partOf x = p) = Finset.univ := by
                  ext x; simp
                rw [this, Finset.card_univ, Fintype.card_fin]
              · intro p _ q _ hpq; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx hy
                exact hpq ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans hall_le
    have hm_sumR : ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum : ℝ) ≤ (D.M : ℝ) := by
      exact_mod_cast hm_sum
    have hn_sumR : ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum : ℝ) ≤ (D.N : ℝ) := by
      exact_mod_cast hn_sum
    have hCpos : (0 : ℝ) ≤ C_loc + 500 := by unfold C_loc; norm_num
    have h2 : ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.m).sum : ℝ) +
        ((atomParts.map fun ap => (PH.atom ap.1 ap.2).graph.n).sum : ℝ) * llb ≤
        (D.M : ℝ) + (D.N : ℝ) * llb := by
      nlinarith only [hm_sumR, hn_sumR, hllb_ge2]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCpos)
  have hasm := (assembleSubstitution PH fun p hp =>
    (capLocalHierarchy (PH.atom p hp) (constructLocalWithStoredSmall (PH.atom p hp).graph).val).val).property
  have hasmR : (((assembleSubstitution PH fun p hp =>
      (capLocalHierarchy (PH.atom p hp) (constructLocalWithStoredSmall (PH.atom p hp).graph).val).val).val.cost
        : ℕ) : ℝ) ≤ 120 * (D.M : ℝ) + 220 * (D.N : ℝ) := by exact_mod_cast hasm
  have hparts : PH.numParts ≤ D.N := by
    simpa using Fintype.card_le_of_surjective PH.partOf PH.partOf_surj
  have hcacheR : (2 : ℝ) * PH.numParts ≤ 2 * (D.N : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 hparts
  have hcost : (substituteAtoms PH).cost = 2 * PH.numParts +
      (runAtomCapsAux PH atomParts).cost +
      (assembleSubstitution PH (fun p hp =>
        (capLocalHierarchy (PH.atom p hp) (constructLocalWithStoredSmall (PH.atom p hp).graph).val).val)).val.cost := by
    simpa only [substituteAtoms, runAtomCapsAux_cost, atomParts] using
      substituteAtomsUsing_cost_eq PH constructLocalWithStoredSmall
  rw [hcost]
  have hM0 : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
  have hNl : 2 * (D.N : ℝ) ≤ (D.N : ℝ) * llb := by nlinarith
  unfold C_sub
  push_cast
  nlinarith

end Substitution

end SSSP.Local

