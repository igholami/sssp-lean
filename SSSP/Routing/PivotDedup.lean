import SSSP.Routing.PivotGraph
import SSSP.Routing.SamplePrimitives
import SSSP.Model.CostModel
import SSSP.Primitives.SearchSelect
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Certificate Parameters and Parallel-Edge Deduplication (Section 6.3)

Formalizes certificate parameters (`certU`, `certG`, `certPExp`, `certP`),
`SimpleEdgeList`, and parallel-edge deduplication (`dedupPivotEdges`,
`dedupPivotEdges_spec`) in `O(M + t)` operations via two stable
`countingSort` passes plus a linear minimum-weight representative scan.
-/

set_option autoImplicit false

namespace SSSP.Routing

open SSSP.Model SSSP.Primitives
open scoped Classical

/-! ## Section 1: Certificate Parameters -/

/-- Logarithmic scale parameter `u = ⌈log₂(t + 2)⌉`. -/
def certU (G : PivotGraph) : ℕ := uParam G.t

/-- Critical-edge girth parameter `g(t) = 4 * ⌈log₂(t + 2)⌉ + 3`. -/
def certG (G : PivotGraph) : ℕ := g G.t

/-- Power-of-two exponent `pExp = ⌈log₂(8 * 256 * g(t) * u^2)⌉`. -/
def certPExp (G : PivotGraph) : ℕ :=
  Nat.clog 2 (8 * 256 * g G.t * (uParam G.t) ^ 2)

/-- Certificate stretch factor `P = 2 ^ pExp`, an explicit power of two of order `log³(t + 2)`. -/
noncomputable def certP (G : PivotGraph) : ℝ :=
  (2 : ℝ) ^ certPExp G

theorem certP_ge_one (G : PivotGraph) : (1 : ℝ) ≤ certP G := by
  unfold certP
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem certP_pos (G : PivotGraph) : (0 : ℝ) < certP G := by
  linarith [certP_ge_one G]

theorem certP_ge_bound (G : PivotGraph) :
    8 * 256 * (g G.t : ℝ) * (uParam G.t : ℝ) ^ 2 ≤ certP G := by
  unfold certP certPExp
  have hnat : 8 * 256 * g G.t * (uParam G.t) ^ 2 ≤
      2 ^ Nat.clog 2 (8 * 256 * g G.t * (uParam G.t) ^ 2) :=
    Nat.le_pow_clog (by norm_num) _
  have hreal : ((8 * 256 * g G.t * (uParam G.t) ^ 2 : ℕ) : ℝ) ≤
      ((2 ^ Nat.clog 2 (8 * 256 * g G.t * (uParam G.t) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc 8 * 256 * (g G.t : ℝ) * (uParam G.t : ℝ) ^ 2
      = ((8 * 256 * g G.t * (uParam G.t) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 ^ Nat.clog 2 (8 * 256 * g G.t * (uParam G.t) ^ 2) : ℕ) : ℝ) := hreal
    _ = (2 : ℝ) ^ Nat.clog 2 (8 * 256 * g G.t * (uParam G.t) ^ 2) := by push_cast; rfl

theorem certP_le_bound (G : PivotGraph) :
    certP G ≤ 16 * 256 * (4 * (uParam G.t : ℝ) + 3) * (uParam G.t : ℝ) ^ 2 := by
  unfold certP certPExp
  set m := 8 * 256 * g G.t * (uParam G.t) ^ 2
  have hu1 : 1 ≤ uParam G.t := Nat.clog_pos (by norm_num) (by omega)
  have hg7 : 7 ≤ g G.t := g_ge_seven G.t
  have hm2 : 2 ≤ m := by
    have : 1 ≤ (uParam G.t) ^ 2 := by nlinarith
    have : 8 * 256 * 7 * 1 ≤ m := by
      dsimp only [m]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hg7) this
    omega
  have hc_pos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have hpow : 2 ^ Nat.clog 2 m ≤ 2 * m := by
    have h1 : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ]
      ring
    omega
  have hg_eq : (g G.t : ℝ) = 4 * (uParam G.t : ℝ) + 3 := by
    unfold g uParam; push_cast; ring
  have hreal : (2 : ℝ) ^ Nat.clog 2 m ≤ (2 * m : ℕ) := by exact_mod_cast hpow
  calc (2 : ℝ) ^ Nat.clog 2 m ≤ ((2 * m : ℕ) : ℝ) := hreal
    _ = 16 * 256 * (g G.t : ℝ) * (uParam G.t : ℝ) ^ 2 := by
        dsimp only [m]; push_cast; ring
    _ = 16 * 256 * (4 * (uParam G.t : ℝ) + 3) * (uParam G.t : ℝ) ^ 2 := by rw [hg_eq]

theorem certPExp_le (G : PivotGraph) : certPExp G ≤ 25 * uParam G.t := by
  unfold certPExp
  have hu1 : 1 ≤ uParam G.t := Nat.clog_pos (by norm_num) (by omega)
  have hg_le : g G.t ≤ 7 * uParam G.t := by unfold g uParam at *; omega
  have hu_pow : uParam G.t ≤ 2 ^ uParam G.t := Nat.le_of_lt Nat.lt_two_pow_self
  have hm_le : 8 * 256 * g G.t * (uParam G.t) ^ 2 ≤ 2 ^ (25 * uParam G.t) := by
    have h1 : 8 * 256 * g G.t * (uParam G.t) ^ 2 ≤ 2 ^ 14 * (uParam G.t) ^ 3 := by
      have h16 : 8 * 256 * 7 ≤ 2 ^ 14 := by norm_num
      calc 8 * 256 * g G.t * (uParam G.t) ^ 2
          ≤ 8 * 256 * (7 * uParam G.t) * (uParam G.t) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg_le)
        _ = (8 * 256 * 7) * (uParam G.t) ^ 3 := by ring
        _ ≤ 2 ^ 14 * (uParam G.t) ^ 3 := Nat.mul_le_mul_right _ h16
    have h2 : (uParam G.t) ^ 3 ≤ 2 ^ (3 * uParam G.t) := by
      calc (uParam G.t) ^ 3 ≤ (2 ^ uParam G.t) ^ 3 := Nat.pow_le_pow_left hu_pow 3
        _ = 2 ^ (3 * uParam G.t) := by rw [← pow_mul, mul_comm]
    have h3 : 2 ^ 14 * 2 ^ (3 * uParam G.t) = 2 ^ (14 + 3 * uParam G.t) :=
      (pow_add 2 14 (3 * uParam G.t)).symm
    have h4 : 2 ^ (14 + 3 * uParam G.t) ≤ 2 ^ (25 * uParam G.t) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 8 * 256 * g G.t * (uParam G.t) ^ 2
        ≤ 2 ^ 14 * (uParam G.t) ^ 3 := h1
      _ ≤ 2 ^ 14 * 2 ^ (3 * uParam G.t) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (14 + 3 * uParam G.t) := h3
      _ ≤ 2 ^ (25 * uParam G.t) := h4
  exact Nat.clog_le_of_le_pow hm_le

/-! ## Section 2: Parallel-Edge Deduplication in `O(M + t)` Operations -/

/-- Canonical orientation of an edge `e : Fin G.M` as `(min u v, max u v) : Fin G.t × Fin G.t`. -/
private def orientEdge (G : PivotGraph) (e : Fin G.M) : Fin G.t × Fin G.t :=
  if G.u e ≤ G.v e then (G.u e, G.v e) else (G.v e, G.u e)

private theorem orientEdge_eq_iff (G : PivotGraph) (e1 e2 : Fin G.M) :
    orientEdge G e1 = orientEdge G e2 ↔ s(G.u e1, G.v e1) = s(G.u e2, G.v e2) := by
  unfold orientEdge
  rw [Sym2.eq_iff]
  split_ifs with h1 h2 h2
  · constructor
    · intro h; exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact Prod.ext hu hv
      · have heq : G.u e1 = G.v e1 := le_antisymm h1 (by rw [hu, hv]; exact h2)
        exact absurd heq (G.loopless e1)
  · constructor
    · intro h; exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · have hle : G.u e2 ≤ G.v e2 := by rw [← hu, ← hv]; exact h1
        exact absurd hle h2
      · exact Prod.ext hu hv
  · constructor
    · intro h; exact Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · have hle : G.u e1 ≤ G.v e1 := by rw [hu, hv]; exact h2
        exact absurd hle h1
      · exact Prod.ext hv hu
  · constructor
    · intro h; exact Or.inl ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact Prod.ext hv hu
      · have hle : G.v e1 ≤ G.u e1 := le_of_not_ge h1
        have hle2 : G.v e2 ≤ G.u e2 := le_of_not_ge h2
        have heq : G.u e1 = G.v e1 := le_antisymm (by rw [hu, hv]; exact hle2) hle
        exact absurd heq (G.loopless e1)

/-- Lexicographic order on `Fin t × Fin t`. -/
private def pairLexLe {t : ℕ} (a b : Fin t × Fin t) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private theorem pairLexLe_antisymm {t : ℕ} {a b : Fin t × Fin t}
    (h1 : pairLexLe a b) (h2 : pairLexLe b a) : a = b := by
  rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · rw [he2] at h1; exact absurd h1 (lt_irrefl _)
  · rw [he1] at h2; exact absurd h2 (lt_irrefl _)
  · exact Prod.ext he1 (le_antisymm hl1 hl2)

/-- Assign a target representative `best` to every edge in `members` in `Comp`, costing `|members|`. -/
private def writeBestRun {M : ℕ} (best : Fin M) (bestMap : Fin M → Fin M) :
    List (Fin M) → Comp (Fin M → Fin M)
  | [] => Comp.pure bestMap
  | e :: rest =>
    Comp.bind (Comp.emit .arrayWrite (Function.update bestMap e best)) fun m' =>
      writeBestRun best m' rest

private theorem writeBestRun_spec {M : ℕ} (best : Fin M) (bestMap : Fin M → Fin M) (ms : List (Fin M)) :
    (∀ e, (writeBestRun best bestMap ms).val e = if e ∈ ms then best else bestMap e) ∧
    (writeBestRun best bestMap ms).cost = ms.length := by
  induction ms generalizing bestMap with
  | nil => simp [writeBestRun]
  | cons a rest ih =>
    unfold writeBestRun
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
    have hih := ih (Function.update bestMap a best)
    refine ⟨fun e => ?_, by omega⟩
    rw [hih.1 e]
    by_cases hr : e ∈ rest
    · simp [hr]
    · by_cases hea : e = a
      · subst hea; simp [hr]
      · simp [hr, hea, Function.update_of_ne hea]

/-- Linear scan over edges sorted lexicographically by `orientEdge G`, keeping one minimum-weight
representative per distinct endpoint pair and mapping every edge in each run to that representative. -/
private noncomputable def dedupScan (G : PivotGraph) :
    List (Fin G.M) →
    Option (Fin G.M × Fin G.t × Fin G.t × List (Fin G.M)) →
    List (Fin G.M) → (Fin G.M → Fin G.M) →
    Comp (List (Fin G.M) × (Fin G.M → Fin G.M))
  | [], none, reps, bestMap => Comp.pure (reps, bestMap)
  | [], some (best, _, _, members), reps, bestMap =>
    Comp.bind (writeBestRun best bestMap members) fun bm' =>
      Comp.pure (best :: reps, bm')
  | e :: rest, none, reps, bestMap =>
    Comp.bind (Comp.emitN .arrayRead 2 ()) fun _ =>
      dedupScan G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e])) reps bestMap
  | e :: rest, some (best, k1, k2, members), reps, bestMap =>
    Comp.bind (Comp.emitN .arrayRead 2 ()) fun _ =>
      if k1 = (orientEdge G e).1 ∧ k2 = (orientEdge G e).2 then
        Comp.bind (Comp.realLt (G.a e) (G.a best)) fun isSmaller =>
          let best' := if isSmaller then e else best
          dedupScan G rest (some (best', k1, k2, e :: members)) reps bestMap
      else
        Comp.bind (writeBestRun best bestMap members) fun bm' =>
          dedupScan G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e])) (best :: reps) bm'

private structure DedupScanInv (G : PivotGraph) (xs : List (Fin G.M))
    (cur : Option (Fin G.M × Fin G.t × Fin G.t × List (Fin G.M)))
    (reps : List (Fin G.M)) (bestMap : Fin G.M → Fin G.M) (done : Finset (Fin G.M)) : Prop where
  xs_nd : xs.Nodup
  xs_lex : xs.Pairwise (fun a b => pairLexLe (orientEdge G a) (orientEdge G b))
  reps_nd : (reps.map (orientEdge G)).Nodup
  done_disj : ∀ e ∈ xs, e ∉ done
  done_spec : ∀ e ∈ done,
    bestMap e ∈ reps ∧ orientEdge G (bestMap e) = orientEdge G e ∧ G.a (bestMap e) ≤ G.a e
  done_lt_xs : ∀ d ∈ done, ∀ e ∈ xs, orientEdge G d ≠ orientEdge G e
  reps_in_done : ∀ r ∈ reps, r ∈ done
  cur_inv : match cur with
    | none => True
    | some (best, k1, k2, members) =>
      best ∈ members ∧
      members.Nodup ∧
      (∀ m ∈ members, orientEdge G m = (k1, k2) ∧ G.a best ≤ G.a m) ∧
      (∀ m ∈ members, m ∉ done) ∧
      (∀ m ∈ members, m ∉ xs) ∧
      (∀ r ∈ reps, orientEdge G r ≠ (k1, k2)) ∧
      (∀ e ∈ xs, pairLexLe (k1, k2) (orientEdge G e))

private theorem dedupScan_spec (G : PivotGraph) :
    ∀ (xs : List (Fin G.M))
      (cur : Option (Fin G.M × Fin G.t × Fin G.t × List (Fin G.M)))
      (reps : List (Fin G.M)) (bestMap : Fin G.M → Fin G.M) (done : Finset (Fin G.M)),
      DedupScanInv G xs cur reps bestMap done →
      let res := (dedupScan G xs cur reps bestMap).val
      let curMem : Finset (Fin G.M) := match cur with | none => ∅ | some (_, _, _, ms) => ms.toFinset
      let allE : Finset (Fin G.M) := done ∪ curMem ∪ xs.toFinset
      (res.1.map (orientEdge G)).Nodup ∧
      res.1.length ≤ allE.card ∧
      (∀ e ∈ allE, res.2 e ∈ res.1 ∧ orientEdge G (res.2 e) = orientEdge G e ∧ G.a (res.2 e) ≤ G.a e) ∧
      (dedupScan G xs cur reps bestMap).cost ≤
        4 * xs.length + (match cur with | none => 0 | some (_, _, _, ms) => ms.length) := by
  intro xs
  induction xs with
  | nil =>
    intro cur reps bestMap done hinv
    cases cur with
    | none =>
      simp only [dedupScan, Comp.pure_val, Comp.pure_cost, List.toFinset_nil, Finset.union_empty,
        List.length_nil]
      have hlen : reps.length ≤ done.card := by
        have hnd_r : reps.Nodup := List.Nodup.of_map _ hinv.reps_nd
        calc reps.length = reps.toFinset.card := (List.toFinset_card_of_nodup hnd_r).symm
          _ ≤ done.card := Finset.card_le_card (fun r hr => hinv.reps_in_done r (List.mem_toFinset.mp hr))
      exact ⟨hinv.reps_nd, hlen, hinv.done_spec, by omega⟩
    | some quad =>
      rcases quad with ⟨best, k1, k2, members⟩
      obtain ⟨hbm, hmnd, hmspec, hmdisj, _, hrmk, _⟩ := hinv.cur_inv
      unfold dedupScan
      simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, add_zero,
        List.toFinset_nil, Finset.union_empty, List.length_nil]
      have hwb := writeBestRun_spec best bestMap members
      have hnd_new : ((best :: reps).map (orientEdge G)).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hinv.reps_nd⟩
        intro hmem
        obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
        exact hrmk r hr (hreq.trans (hmspec best hbm).1)
      have hlen : (best :: reps).length ≤ (done ∪ members.toFinset).card := by
        have hnd_r : (best :: reps).Nodup := List.Nodup.of_map _ hnd_new
        calc (best :: reps).length = (best :: reps).toFinset.card := (List.toFinset_card_of_nodup hnd_r).symm
          _ ≤ (done ∪ members.toFinset).card := Finset.card_le_card fun r hr => by
              rw [List.mem_toFinset, List.mem_cons] at hr
              rcases hr with rfl | hr'
              · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hbm)
              · exact Finset.mem_union_left _ (hinv.reps_in_done r hr')
      refine ⟨hnd_new, hlen, fun e he => ?_, by omega⟩
      rw [hwb.1 e]
      rcases Finset.mem_union.mp he with hed | hem
      · have he_not_m : e ∉ members := fun hm => hmdisj e hm hed
        simp only [he_not_m, ↓reduceIte]
        obtain ⟨hr, ho, ha⟩ := hinv.done_spec e hed
        exact ⟨List.mem_cons_of_mem _ hr, ho, ha⟩
      · have he_m : e ∈ members := List.mem_toFinset.mp hem
        simp only [he_m, ↓reduceIte]
        exact ⟨List.mem_cons_self .., (hmspec best hbm).1.trans (hmspec e he_m).1.symm, (hmspec e he_m).2⟩
  | cons e rest ih =>
    intro cur reps bestMap done hinv
    obtain ⟨he_not_rest, hrest_nd⟩ := List.nodup_cons.mp hinv.xs_nd
    obtain ⟨he_lex, hrest_lex⟩ := List.pairwise_cons.mp hinv.xs_lex
    have he_not_done : e ∉ done := hinv.done_disj e (List.mem_cons_self ..)
    cases cur with
    | none =>
      unfold dedupScan
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
      have hinv' : DedupScanInv G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e])) reps bestMap done := by
        refine ⟨hrest_nd, hrest_lex, hinv.reps_nd, fun a ha => hinv.done_disj a (List.mem_cons_of_mem _ ha),
          hinv.done_spec, fun d hd a ha => hinv.done_lt_xs d hd a (List.mem_cons_of_mem _ ha),
          hinv.reps_in_done, ?_⟩
        refine ⟨List.mem_cons_self .., List.nodup_singleton e, fun m hm => ?_, fun m hm => ?_,
          fun m hm => ?_, fun r hr => ?_, fun a ha => he_lex a ha⟩
        · rw [List.mem_singleton.mp hm]; exact ⟨rfl, le_refl _⟩
        · rw [List.mem_singleton.mp hm]; exact he_not_done
        · rw [List.mem_singleton.mp hm]; exact he_not_rest
        · exact hinv.done_lt_xs r (hinv.reps_in_done r hr) e (List.mem_cons_self ..)
      have hih := ih _ reps bestMap done hinv'
      have hun : done ∪ ({e} : Finset (Fin G.M)) ∪ rest.toFinset = done ∪ ∅ ∪ (e :: rest).toFinset := by
        ext a; simp [or_left_comm, or_comm, or_assoc]
      have hih' :
          ((dedupScan G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e])) reps bestMap).val.1.map
            (orientEdge G)).Nodup ∧
          (dedupScan G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e])) reps bestMap).val.1.length ≤
            (done ∪ ({e} : Finset (Fin G.M)) ∪ rest.toFinset).card ∧
          (∀ a ∈ done ∪ ({e} : Finset (Fin G.M)) ∪ rest.toFinset,
            let res := (dedupScan G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e])) reps bestMap).val
            res.2 a ∈ res.1 ∧ orientEdge G (res.2 a) = orientEdge G a ∧ G.a (res.2 a) ≤ G.a a) ∧
          (dedupScan G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e])) reps bestMap).cost ≤
            4 * rest.length + 1 := by
        simpa using hih
      rw [hun] at hih'
      exact ⟨hih'.1, hih'.2.1, hih'.2.2.1, by omega⟩
    | some quad =>
      rcases quad with ⟨best, k1, k2, members⟩
      obtain ⟨hbm, hmnd, hmspec, hmdisj, hmxs, hrmk, hmklex⟩ := hinv.cur_inv
      have he_not_m : e ∉ members := fun hm => hmxs e hm (List.mem_cons_self ..)
      unfold dedupScan
      simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost, List.length_cons]
      by_cases hsame : k1 = (orientEdge G e).1 ∧ k2 = (orientEdge G e).2
      · rw [if_pos hsame]
        simp only [Comp.bind_val', Comp.bind_cost', Comp.realLt_cost]
        have hoe : orientEdge G e = (k1, k2) := Prod.ext hsame.1.symm hsame.2.symm
        set best' := if (Comp.realLt (G.a e) (G.a best)).val then e else best
        have hbest'_in : best' ∈ e :: members := by
          dsimp only [best']; split_ifs
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ hbm
        have hbest'_le : ∀ m ∈ e :: members, orientEdge G m = (k1, k2) ∧ G.a best' ≤ G.a m := by
          intro m hm
          have hcomp : G.a best' ≤ G.a e ∧ G.a best' ≤ G.a best := by
            dsimp only [best', Comp.realLt, Comp.emit_val]
            by_cases hlt : G.a e < G.a best
            · simp only [decide_eq_true hlt, ↓reduceIte]; exact ⟨le_refl _, le_of_lt hlt⟩
            · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]; exact ⟨le_of_not_gt hlt, le_refl _⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨hoe, hcomp.1⟩
          · exact ⟨(hmspec m hm').1, hcomp.2.trans (hmspec m hm').2⟩
        have hinv' : DedupScanInv G rest (some (best', k1, k2, e :: members)) reps bestMap done := by
          refine ⟨hrest_nd, hrest_lex, hinv.reps_nd,
            fun a ha => hinv.done_disj a (List.mem_cons_of_mem _ ha),
            hinv.done_spec, fun d hd a ha => hinv.done_lt_xs d hd a (List.mem_cons_of_mem _ ha),
            hinv.reps_in_done, ?_⟩
          refine ⟨hbest'_in, List.nodup_cons.mpr ⟨he_not_m, hmnd⟩, hbest'_le, ?_, ?_, hrmk,
            fun a ha => hmklex a (List.mem_cons_of_mem _ ha)⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact he_not_done
            · exact hmdisj m hm'
          · intro m hm hm_rest
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact he_not_rest hm_rest
            · exact hmxs m hm' (List.mem_cons_of_mem _ hm_rest)
        have hih := ih _ reps bestMap done hinv'
        have hun : done ∪ (e :: members).toFinset ∪ rest.toFinset = done ∪ members.toFinset ∪ (e :: rest).toFinset := by
          ext a; simp [or_left_comm, or_comm, or_assoc]
        dsimp only at hih
        rw [hun] at hih
        have hc := hih.2.2.2
        simp only [List.length_cons] at hc
        exact ⟨hih.1, hih.2.1, hih.2.2.1, by omega⟩
      · rw [if_neg hsame]
        simp only [Comp.bind_val', Comp.bind_cost']
        have hwb := writeBestRun_spec best bestMap members
        set bm' := (writeBestRun best bestMap members).val
        have hne_oe : orientEdge G e ≠ (k1, k2) := by
          intro h; apply hsame; exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        have hnd_reps' : ((best :: reps).map (orientEdge G)).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hinv.reps_nd⟩
          intro hmem
          obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
          exact hrmk r hr (hreq.trans (hmspec best hbm).1)
        have hlt_rest : ∀ a ∈ e :: rest, orientEdge G a ≠ (k1, k2) := by
          intro a ha heq
          have h1 : pairLexLe (orientEdge G e) (k1, k2) := by
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact heq ▸ Or.inr ⟨rfl, le_refl _⟩
            · exact heq ▸ he_lex a ha'
          have h2 : pairLexLe (k1, k2) (orientEdge G e) := hmklex e (List.mem_cons_self ..)
          exact hne_oe (pairLexLe_antisymm h1 h2)
        have hinv' : DedupScanInv G rest (some (e, (orientEdge G e).1, (orientEdge G e).2, [e]))
            (best :: reps) bm' (done ∪ members.toFinset) := by
          refine ⟨hrest_nd, hrest_lex, hnd_reps', ?_, ?_, ?_, ?_, ?_⟩
          · intro a ha had
            rcases Finset.mem_union.mp had with hd | hm
            · exact hinv.done_disj a (List.mem_cons_of_mem _ ha) hd
            · exact hmxs a (List.mem_toFinset.mp hm) (List.mem_cons_of_mem _ ha)
          · intro a ha
            rw [show bm' a = _ from hwb.1 a]
            rcases Finset.mem_union.mp ha with hd | hm
            · have ham : a ∉ members := fun h => hmdisj a h hd
              simp only [ham, ↓reduceIte]
              obtain ⟨hr, ho, hle⟩ := hinv.done_spec a hd
              exact ⟨List.mem_cons_of_mem _ hr, ho, hle⟩
            · have ham : a ∈ members := List.mem_toFinset.mp hm
              simp only [ham, ↓reduceIte]
              exact ⟨List.mem_cons_self .., (hmspec best hbm).1.trans (hmspec a ham).1.symm, (hmspec a ham).2⟩
          · intro d hd a ha
            rcases Finset.mem_union.mp hd with hd' | hm
            · exact hinv.done_lt_xs d hd' a (List.mem_cons_of_mem _ ha)
            · rw [(hmspec d (List.mem_toFinset.mp hm)).1]
              exact (hlt_rest a (List.mem_cons_of_mem _ ha)).symm
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hbm)
            · exact Finset.mem_union_left _ (hinv.reps_in_done r hr')
          · refine ⟨List.mem_cons_self .., List.nodup_singleton e, fun m hm => ?_, fun m hm => ?_,
              fun m hm => ?_, fun r hr => ?_, fun a ha => he_lex a ha⟩
            · rw [List.mem_singleton.mp hm]; exact ⟨rfl, le_refl _⟩
            · rw [List.mem_singleton.mp hm]
              intro hu; rcases Finset.mem_union.mp hu with hd | hm'
              · exact he_not_done hd
              · exact he_not_m (List.mem_toFinset.mp hm')
            · rw [List.mem_singleton.mp hm]; exact he_not_rest
            · rcases List.mem_cons.mp hr with rfl | hr'
              · rw [(hmspec r hbm).1]; exact hne_oe.symm
              · exact hinv.done_lt_xs r (hinv.reps_in_done r hr') e (List.mem_cons_self ..)
        have hih := ih _ (best :: reps) bm' (done ∪ members.toFinset) hinv'
        have hun : done ∪ members.toFinset ∪ ({e} : Finset (Fin G.M)) ∪ rest.toFinset =
            done ∪ members.toFinset ∪ (e :: rest).toFinset := by
          ext a; simp [or_left_comm, or_comm, or_assoc]
        dsimp only at hih
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hih
        rw [hun] at hih
        have hc := hih.2.2.2
        simp only [List.length_singleton] at hc
        exact ⟨hih.1, hih.2.1, hih.2.2.1, by omega⟩

/-- A list of edges `U : List (Fin G.M)` is simple if its unordered endpoint pairs are distinct. -/
def SimpleEdgeList (G : PivotGraph) (U : List (Fin G.M)) : Prop :=
  (U.map fun e => s(G.u e, G.v e)).Nodup

theorem SimpleEdgeList.nodup {G : PivotGraph} {U : List (Fin G.M)} (h : SimpleEdgeList G U) :
    U.Nodup := List.Nodup.of_map _ h

theorem SimpleEdgeList.length_le_sq {G : PivotGraph} {U : List (Fin G.M)} (h : SimpleEdgeList G U) :
    U.length ≤ G.t * G.t := by
  have hsub : (U.map fun e => (G.u e, G.v e)).Nodup := by
    unfold SimpleEdgeList at h
    have : U.map (fun e => s(G.u e, G.v e)) = (U.map fun e => (G.u e, G.v e)).map (fun p => s(p.1, p.2)) := by
      simp [List.map_map]
    rw [this] at h
    exact List.Nodup.of_map _ h
  have hlen := hsub.length_le_card
  simp only [List.length_map, Fintype.card_prod, Fintype.card_fin] at hlen
  exact hlen

theorem SimpleEdgeList.two_le_t_of_pos {G : PivotGraph} {U : List (Fin G.M)}
    (_h : SimpleEdgeList G U) (hpos : 0 < U.length) : 2 ≤ G.t := by
  have hne : U ≠ [] := List.ne_nil_of_length_pos hpos
  obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hne_uv : G.u e ≠ G.v e := G.loopless e
  by_contra hlt
  have ht1 : G.t ≤ 1 := by omega
  have hu := (G.u e).isLt
  have hv := (G.v e).isLt
  exact hne_uv (Fin.ext (by omega))

/-- Deduplicate parallel edges in `G` in `O(G.M + G.t)` operations using two stable
`countingSort G.t` passes followed by a linear minimum-weight representative scan. -/
noncomputable def dedupPivotEdges (G : PivotGraph) : Comp (List (Fin G.M) × (Fin G.M → Fin G.M)) :=
  Comp.bind (countingSort G.t (fun e => (orientEdge G e).2) (List.finRange G.M)) fun xs1 =>
  Comp.bind (countingSort G.t (fun e => (orientEdge G e).1) xs1) fun xs2 =>
    dedupScan G xs2 none [] id

theorem dedupPivotEdges_spec (G : PivotGraph) :
    let res := (dedupPivotEdges G).val
    SimpleEdgeList G res.1 ∧
    res.1.length ≤ G.M ∧
    res.1.length ≤ G.t * G.t ∧
    (∀ e : Fin G.M, res.2 e ∈ res.1 ∧
      s(G.u (res.2 e), G.v (res.2 e)) = s(G.u e, G.v e) ∧
      G.a (res.2 e) ≤ G.a e) ∧
    (dedupPivotEdges G).cost ≤ 18 * G.M + 14 * G.t := by
  dsimp only
  set c1 := countingSort G.t (fun e => (orientEdge G e).2) (List.finRange G.M)
  set xs1 := c1.val
  set c2 := countingSort G.t (fun e => (orientEdge G e).1) xs1
  set xs2 := c2.val
  have hp1 : xs1.Perm (List.finRange G.M) := countingSort_perm G.t _ _
  have hs1 : xs1.Pairwise (fun a b => (orientEdge G a).2 ≤ (orientEdge G b).2) := countingSort_sorted G.t _ _
  have hp2 : xs2.Perm xs1 := countingSort_perm G.t _ _
  have hs2 : xs2.Pairwise (fun a b => (orientEdge G a).1 ≤ (orientEdge G b).1) := countingSort_sorted G.t _ _
  have hperm : xs2.Perm (List.finRange G.M) := hp2.trans hp1
  have hnd2 : xs2.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange G.M)
  have hlen1 : xs1.length = G.M := by rw [hp1.length_eq, List.length_finRange]
  have hlen2 : xs2.length = G.M := by rw [hperm.length_eq, List.length_finRange]
  have hlex2 : xs2.Pairwise (fun a b => pairLexLe (orientEdge G a) (orientEdge G b)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 : (orientEdge G xs2[i]).1 ≤ (orientEdge G xs2[j]).1 :=
      (List.pairwise_iff_getElem.mp hs2) i j hi hj hij
    rcases lt_or_eq_of_le h1 with hlt | heq
    · exact Or.inl hlt
    · right; refine ⟨heq, ?_⟩
      set k := (orientEdge G xs2[i]).1
      have hstab := countingSort_stable G.t (fun e => (orientEdge G e).1) xs1 k
      have hf_pair : (xs2.filter fun x => decide ((orientEdge G x).1 = k)).Pairwise
          (fun a b => (orientEdge G a).2 ≤ (orientEdge G b).2) := by
        rw [hstab]; exact hs1.filter _
      have hsub_pair : ∀ (l : List (Fin G.M)) (p : Fin G.M → Bool) (a b : Fin G.M),
          l.Nodup → (l.filter p).Pairwise (fun u v => (orientEdge G u).2 ≤ (orientEdge G v).2) →
          p a = true → p b = true →
          ∀ (i' j' : ℕ) (hi' : i' < l.length) (hj' : j' < l.length),
            i' < j' → l[i']'hi' = a → l[j']'hj' = b →
            (orientEdge G a).2 ≤ (orientEdge G b).2 := by
        intro l p a b hnd hf hpa hpb
        induction l with
        | nil => intro i' _ hi'; simp at hi'
        | cons x tl ih =>
          intro i' j' hi' hj' hij' hgi hgj
          obtain ⟨hx_not, htl_nd⟩ := List.nodup_cons.mp hnd
          rw [List.filter_cons] at hf
          cases i' with
          | zero =>
            cases j' with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_zero] at hgi
              simp only [List.getElem_cons_succ] at hgj
              subst hgi
              simp only [hpa, ↓reduceIte, List.pairwise_cons] at hf
              have hb_mem : b ∈ tl.filter p := List.mem_filter.mpr ⟨hgj ▸ List.getElem_mem _, hpb⟩
              exact hf.1 b hb_mem
          | succ i' =>
            cases j' with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ] at hgi hgj
              have hf' : (tl.filter p).Pairwise (fun u v => (orientEdge G u).2 ≤ (orientEdge G v).2) := by
                split_ifs at hf
                · exact (List.pairwise_cons.mp hf).2
                · exact hf
              exact ih htl_nd hf' i' j' (by simpa using hi') (by simpa using hj') (by omega) hgi hgj
      exact hsub_pair xs2 (fun x => decide ((orientEdge G x).1 = k)) xs2[i] xs2[j] hnd2 hf_pair
        (by simp [k]) (by simp [k, heq]) i j hi hj hij rfl rfl
  have hinv0 : DedupScanInv G xs2 none [] id ∅ :=
    ⟨hnd2, hlex2, List.nodup_nil, fun _ _ => Finset.notMem_empty _,
     fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h List.not_mem_nil, trivial⟩
  have hscan := dedupScan_spec G xs2 none [] id ∅ hinv0
  have hall : (∅ : Finset (Fin G.M)) ∪ ∅ ∪ xs2.toFinset = Finset.univ := by
    ext e; simp [hperm.mem_iff]
  dsimp only at hscan
  rw [hall] at hscan
  have hsimple : SimpleEdgeList G (dedupScan G xs2 none [] id).val.1 := by
    unfold SimpleEdgeList
    have hnd_o := hscan.1
    rw [List.nodup_iff_injective_getElem] at hnd_o ⊢
    intro i j heq
    have hi : i.val < (dedupScan G xs2 none [] id).val.1.length := by simpa using i.isLt
    have hj : j.val < (dedupScan G xs2 none [] id).val.1.length := by simpa using j.isLt
    simp only [List.getElem_map] at heq
    have hoe : orientEdge G ((dedupScan G xs2 none [] id).val.1[i.val]'hi) =
        orientEdge G ((dedupScan G xs2 none [] id).val.1[j.val]'hj) :=
      (orientEdge_eq_iff G _ _).mpr heq
    have h1 := hnd_o (a₁ := ⟨i.val, by simpa using hi⟩) (a₂ := ⟨j.val, by simpa using hj⟩)
      (by simpa using hoe)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  unfold dedupPivotEdges
  simp only [Comp.bind_val', Comp.bind_cost']
  refine ⟨hsimple, ?_, hsimple.length_le_sq, fun e => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin G.M)).card = G.M := Fintype.card_fin G.M
    simpa [hcard] using hscan.2.1
  · obtain ⟨hmem, hoe, ha⟩ := hscan.2.2.1 e (Finset.mem_univ e)
    exact ⟨hmem, (orientEdge_eq_iff G _ _).mp hoe, ha⟩
  · have hc1 : c1.cost ≤ 7 * (G.M + G.t) := by
      simpa [List.length_finRange] using countingSort_cost_le G.t (fun e => (orientEdge G e).2) (List.finRange G.M)
    have hc2 : c2.cost ≤ 7 * (G.M + G.t) := by
      simpa [hlen1] using countingSort_cost_le G.t (fun e => (orientEdge G e).1) xs1
    have hc3 : (dedupScan G xs2 none [] id).cost ≤ 4 * G.M := by
      have := hscan.2.2.2; rw [hlen2] at this; omega
    change c1.cost + (c2.cost + (dedupScan G xs2 none [] id).cost) ≤ 18 * G.M + 14 * G.t
    omega

end SSSP.Routing
