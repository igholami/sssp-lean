import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Disjoint Sets for Ordered Merge Events (Section 3.3, Lemma 3.6)

Implements union-by-rank with path compression on `k` items (`Fin k`) inside
the `Comp` cost model, proves exact connected-component correctness, and proves
Lemma 3.6 (`lem:unions`): initialization and `Q` union/find operations take
`O(Q + k * τ(k))` total time via the three-band potential analysis with
`b₃ = 1 + L(k)`, `b₂ = ⌈log₂(b₃ + 1)⌉`, and `b₁ = ⌈log₂(b₂ + 1)⌉`.
-/

set_option autoImplicit false

namespace SSSP.Primitives

open SSSP.Model

/-! ### State and Operations -/

/-- Disjoint-set forest state on `k` items: parent pointers and ranks. -/
structure UFState (k : ℕ) where
  parent : Fin k → Fin k
  rank : Fin k → ℕ

/-- Follow parent pointers for up to `fuel` steps until reaching a root. -/
def followParent {k : ℕ} (s : UFState k) : ℕ → Fin k → Fin k
  | 0, x => x
  | fuel + 1, x => if s.parent x = x then x else followParent s fuel (s.parent x)

/-- Representative root of `x` in `s`. -/
def rootOf {k : ℕ} (s : UFState k) (x : Fin k) : Fin k :=
  followParent s k x

/-- Operations supported by the disjoint-set structure. -/
inductive UFOp (k : ℕ) where
  | find (x : Fin k)
  | union (x y : Fin k)
  deriving DecidableEq, Repr

/-- Initialize `k` singleton sets, each a root of rank `0`. -/
def ufInit (k : ℕ) : Comp (UFState k) :=
  Comp.emitN .arrayWrite (2 * k) ⟨id, fun _ => 0⟩

/-- Walk from `x` to its root, returning `(root, nonroot_chain)` and recording
`arrayRead` + `wordCmp` for every visited vertex. -/
def ufFindChain {k : ℕ} (s : UFState k) : ℕ → Fin k → Comp (Fin k × List (Fin k))
  | 0, x => Comp.pure (x, [])
  | fuel + 1, x =>
    Comp.bind (Comp.emit .arrayRead (s.parent x)) fun p =>
      Comp.bind (Comp.emit .wordCmp (decide (p = x))) fun isRoot =>
        if isRoot then Comp.pure (x, [])
        else
          Comp.bind (ufFindChain s fuel p) fun res =>
            Comp.pure (res.1, x :: res.2)

/-- Compress every vertex on `chain` directly to root `r`, recording one
`arrayWrite` per updated parent pointer. -/
def ufCompress {k : ℕ} (s : UFState k) (r : Fin k) : List (Fin k) → Comp (UFState k)
  | [] => Comp.pure s
  | v :: vs =>
    Comp.bind (Comp.emit .arrayWrite { s with parent := Function.update s.parent v r }) fun s' =>
      ufCompress s' r vs

/-- `find(x)` with path compression. -/
def ufFind {k : ℕ} (s : UFState k) (x : Fin k) : Comp (Fin k × UFState k) :=
  Comp.bind (ufFindChain s k x) fun res =>
    Comp.bind (ufCompress s res.1 res.2) fun s' =>
      Comp.pure (res.1, s')

/-- Pure rank-based link step in `Comp` given two roots `rx, ry` in `s`. -/
def ufLink {k : ℕ} (s : UFState k) (rx ry : Fin k) : Comp (UFState k) :=
  Comp.bind (Comp.emit .wordCmp (decide (rx = ry))) fun same =>
    if same then Comp.pure s
    else
      Comp.bind (Comp.emit .arrayRead (s.rank rx)) fun rkx =>
        Comp.bind (Comp.emit .arrayRead (s.rank ry)) fun rky =>
          Comp.bind (Comp.emit .wordCmp (decide (rkx < rky))) fun lt1 =>
            if lt1 then
              Comp.emit .arrayWrite
                { s with parent := Function.update s.parent rx ry }
            else
              Comp.bind (Comp.emit .wordCmp (decide (rky < rkx))) fun lt2 =>
                if lt2 then
                  Comp.emit .arrayWrite
                    { s with parent := Function.update s.parent ry rx }
                else
                  Comp.bind (Comp.emit .arrayWrite
                    { s with parent := Function.update s.parent ry rx }) fun s3 =>
                    Comp.bind (Comp.emit .wordAdd (rkx + 1)) fun newRk =>
                      Comp.emit .arrayWrite
                        { s3 with rank := Function.update s3.rank rx newRk }

/-- `union(x, y)` by rank with path compression on both endpoints. -/
def ufUnion {k : ℕ} (s : UFState k) (x y : Fin k) : Comp (UFState k) :=
  Comp.bind (ufFind s x) fun r1 =>
    Comp.bind (ufFind r1.2 y) fun r2 =>
      ufLink r2.2 r1.1 r2.1

/-- Execute a single union/find operation. -/
def ufStep {k : ℕ} (s : UFState k) : UFOp k → Comp (Option (Fin k) × UFState k)
  | .find x => Comp.bind (ufFind s x) fun res => Comp.pure (some res.1, res.2)
  | .union x y => Comp.bind (ufUnion s x y) fun s' => Comp.pure (none, s')

/-- Execute a sequence of operations from a given state. -/
def ufRunFrom {k : ℕ} (s : UFState k) :
    List (UFOp k) → Comp (UFState k × List (Option (Fin k)))
  | [] => Comp.pure (s, [])
  | op :: rest =>
    Comp.bind (ufStep s op) fun step =>
      Comp.bind (ufRunFrom step.2 rest) fun tail =>
        Comp.pure (tail.1, step.1 :: tail.2)

/-- Initialize on `k` items and execute a batch of union/find operations. -/
def ufRunOps (k : ℕ) (ops : List (UFOp k)) :
    Comp (UFState k × List (Option (Fin k))) :=
  Comp.bind (ufInit k) fun s0 => ufRunFrom s0 ops

/-! ### Forest Invariant and Rank Bounds -/

/-- Structural invariant of a union-by-rank forest with path compression. -/
structure UFInv {k : ℕ} (s : UFState k) : Prop where
  rank_lt : ∀ u : Fin k, s.rank u < k
  rank_strict : ∀ u : Fin k, s.parent u ≠ u → s.rank u < s.rank (s.parent u)
  root_size : ∀ u : Fin k, s.parent u = u →
    2 ^ s.rank u ≤ (Finset.univ.filter fun x : Fin k => rootOf s x = u).card
  witness : ∀ r : ℕ, ∃ W : Fin k → Finset (Fin k),
    (∀ u, r ≤ s.rank u → 2 ^ r ≤ (W u).card) ∧
    (∀ u v, u ≠ v → r ≤ s.rank u → r ≤ s.rank v → Disjoint (W u) (W v)) ∧
    (∀ u, r ≤ s.rank u → ∀ x ∈ W u, r ≤ s.rank (rootOf s x))

theorem followParent_isRoot {k : ℕ} {s : UFState k}
    (hlt : ∀ u, s.rank u < k)
    (hstr : ∀ u, s.parent u ≠ u → s.rank u < s.rank (s.parent u)) :
    ∀ fuel x, k ≤ s.rank x + fuel →
      s.parent (followParent s fuel x) = followParent s fuel x := by
  intro fuel
  induction fuel with
  | zero => intro x hx; have := hlt x; omega
  | succ fuel ih =>
    intro x hx
    unfold followParent
    split_ifs with hr
    · exact hr
    · apply ih (s.parent x)
      have := hstr x hr; omega

theorem followParent_eq_of_ge {k : ℕ} {s : UFState k}
    (hlt : ∀ u, s.rank u < k)
    (hstr : ∀ u, s.parent u ≠ u → s.rank u < s.rank (s.parent u)) :
    ∀ f1 f2 x, k ≤ s.rank x + f1 → k ≤ s.rank x + f2 →
      followParent s f1 x = followParent s f2 x := by
  intro f1
  induction f1 with
  | zero => intro f2 x h1; have := hlt x; omega
  | succ f1 ih =>
    intro f2 x h1 h2
    cases f2 with
    | zero => have := hlt x; omega
    | succ f2 =>
      unfold followParent
      split_ifs with hr
      · rfl
      · have hs := hstr x hr
        exact ih f2 (s.parent x) (by omega) (by omega)

theorem rootOf_isRoot {k : ℕ} {s : UFState k} (hs : UFInv s) (x : Fin k) :
    s.parent (rootOf s x) = rootOf s x :=
  followParent_isRoot hs.rank_lt hs.rank_strict k x (by omega)

theorem rootOf_of_isRoot {k : ℕ} {s : UFState k} (_hs : UFInv s) {x : Fin k}
    (hx : s.parent x = x) : rootOf s x = x := by
  cases k with
  | zero => exact Fin.elim0 x
  | succ k' => simp [rootOf, followParent, hx]

theorem rootOf_parent {k : ℕ} {s : UFState k} (hs : UFInv s) (x : Fin k) :
    rootOf s (s.parent x) = rootOf s x := by
  by_cases hx : s.parent x = x
  · rw [hx]
  · cases k with
    | zero => exact Fin.elim0 x
    | succ k' =>
      have hstr := hs.rank_strict x hx
      unfold rootOf
      conv_rhs => simp only [followParent, hx, ↓reduceIte]
      exact followParent_eq_of_ge hs.rank_lt hs.rank_strict (k' + 1) k' (s.parent x)
        (by omega) (by omega)

theorem rank_le_rank_root {k : ℕ} {s : UFState k} (hs : UFInv s) :
    ∀ x : Fin k, s.rank x ≤ s.rank (rootOf s x) := by
  have haux : ∀ fuel (x : Fin k), k ≤ s.rank x + fuel →
      s.rank x ≤ s.rank (followParent s fuel x) := by
    intro fuel
    induction fuel with
    | zero => intro x hx; have := hs.rank_lt x; omega
    | succ fuel ih =>
      intro x hx
      unfold followParent
      split_ifs with hr
      · exact le_refl _
      · have hlt := hs.rank_strict x hr
        have := ih (s.parent x) (by omega)
        omega
  intro x
  exact haux k x (by omega)

/-- At most `k / 2^r` vertices have rank `≥ r`. -/
theorem card_rank_ge_le {k : ℕ} {s : UFState k} (hs : UFInv s) (r : ℕ) :
    (Finset.univ.filter fun u : Fin k => r ≤ s.rank u).card ≤ k / 2 ^ r := by
  obtain ⟨W, hcard, hdisj, _⟩ := hs.witness r
  set S : Finset (Fin k) := Finset.univ.filter fun u : Fin k => r ≤ s.rank u
  have hpow_pos : 0 < 2 ^ r := pow_pos (by norm_num) r
  have hmul : S.card * 2 ^ r ≤ k := by
    calc
      S.card * 2 ^ r = ∑ _u ∈ S, 2 ^ r := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S, (W u).card := by
        apply Finset.sum_le_sum
        intro u hu
        exact hcard u (Finset.mem_filter.mp hu).2
      _ = (S.biUnion W).card := by
        symm
        apply Finset.card_biUnion
        intro u hu v hv huv
        exact hdisj u v huv (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      _ ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  exact (Nat.le_div_iff_mul_le hpow_pos).mpr hmul

/-- Every rank is at most `⌊log₂ k⌋` for `k ≥ 1`. -/
theorem rank_le_log {k : ℕ} {s : UFState k} (hs : UFInv s) (_hk : 1 ≤ k) (u : Fin k) :
    s.rank u ≤ Nat.log 2 k := by
  by_contra hgt
  push Not at hgt
  have h1 : 1 ≤ (Finset.univ.filter fun v : Fin k => Nat.log 2 k + 1 ≤ s.rank v).card := by
    apply Finset.card_pos.mpr
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩⟩
  have h2 := card_rank_ge_le hs (Nat.log 2 k + 1)
  have hpow : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hdiv : k / 2 ^ (Nat.log 2 k + 1) = 0 := Nat.div_eq_of_lt hpow
  omega

/-- The initial state satisfies `UFInv`. -/
theorem ufInit_inv (k : ℕ) : UFInv (ufInit k).val := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; exact lt_of_le_of_lt (Nat.zero_le _) u.isLt
  · intro u hu; exfalso; exact hu rfl
  · intro u _
    have hroot : rootOf (ufInit k).val u = u := by
      cases k with
      | zero => exact Fin.elim0 u
      | succ k' => simp [rootOf, followParent, ufInit]
    have hmem : u ∈ Finset.univ.filter (fun x : Fin k => rootOf (ufInit k).val x = u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hroot⟩
    have hpos : 1 ≤ (Finset.univ.filter (fun x : Fin k => rootOf (ufInit k).val x = u)).card :=
      Finset.card_pos.mpr ⟨u, hmem⟩
    simpa [ufInit] using hpos
  · intro r
    cases r with
    | zero =>
      refine ⟨fun u => {u}, ?_, ?_, ?_⟩
      · intro u _; simp
      · intro u v huv _ _; simp [huv]
      · intro u _ x _; exact Nat.zero_le _
    | succ r =>
      refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
      · intro u hu; simp [ufInit] at hu
      · intro u _ _ hu; simp [ufInit] at hu
      · intro u hu; simp [ufInit] at hu

theorem ufInit_rootOf (k : ℕ) (x : Fin k) : rootOf (ufInit k).val x = x :=
  rootOf_of_isRoot (ufInit_inv k) rfl

/-! ### Path Compression Correctness and Chain Structure -/

/-- Specification of the nonroot chain returned by `ufFindChain`. -/
structure IsParentChain {k : ℕ} (s : UFState k) (x r : Fin k) (chain : List (Fin k)) : Prop where
  isRoot : s.parent r = r
  root_eq : rootOf s x = r
  nodup : chain.Nodup
  nonroot : ∀ v ∈ chain, s.parent v ≠ v
  same_root : ∀ v ∈ chain, rootOf s v = r
  head_or_root : match chain with
    | [] => x = r
    | v :: _ => v = x
  step_link : ∀ (i : ℕ) (hi : i + 1 < chain.length),
    s.parent (chain[i]'(by omega)) = chain[i + 1]'hi
  last_link : ∀ (hne : chain ≠ []),
    s.parent (chain.getLast hne) = r

private theorem IsParentChain.head_eq {k : ℕ} {s : UFState k} {x r : Fin k} {chain : List (Fin k)}
    (hc : IsParentChain s x r chain) (hpos : 0 < chain.length) : chain[0]'hpos = x := by
  have hh := hc.head_or_root
  cases chain with
  | nil => simp at hpos
  | cons hd tl => simpa using hh

private theorem IsParentChain.nil_eq {k : ℕ} {s : UFState k} {x r : Fin k} {chain : List (Fin k)}
    (hc : IsParentChain s x r chain) (hnil : chain = []) : x = r := by
  subst hnil
  exact hc.head_or_root

theorem ufFindChain_spec {k : ℕ} {s : UFState k} (hs : UFInv s) :
    ∀ fuel (x : Fin k), k ≤ s.rank x + fuel →
      let res := (ufFindChain s fuel x).val
      res.1 = rootOf s x ∧
      IsParentChain s x res.1 res.2 ∧
      (ufFindChain s fuel x).cost = 2 * res.2.length + 2 := by
  intro fuel
  induction fuel with
  | zero => intro x hx; have := hs.rank_lt x; omega
  | succ fuel ih =>
    intro x hx
    unfold ufFindChain
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    by_cases hxr : s.parent x = x
    · simp only [hxr, decide_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost, List.length_nil]
      have hrx : rootOf s x = x := rootOf_of_isRoot hs hxr
      refine ⟨hrx.symm, ?_, trivial⟩
      exact ⟨hxr, hrx, List.nodup_nil,
        fun _ h => absurd h (List.not_mem_nil),
        fun _ h => absurd h (List.not_mem_nil),
        rfl,
        fun _ hi => by simp at hi,
        fun hne => absurd rfl hne⟩
    · simp only [hxr, decide_false, Bool.false_eq_true, ↓reduceIte,
        Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, List.length_cons]
      have hstr := hs.rank_strict x hxr
      obtain ⟨hroot_p, hchain_p, hcost_p⟩ := ih (s.parent x) (by omega)
      set res := (ufFindChain s fuel (s.parent x)).val
      have hrx : rootOf s x = res.1 := by rw [hroot_p, rootOf_parent hs x]
      have hx_not_mem : x ∉ res.2 := by
        intro hmem
        have hlt_all : ∀ v ∈ res.2, s.rank (s.parent x) ≤ s.rank v := by
          intro v hv
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
          have hmono : ∀ j (hj : j < res.2.length),
              s.rank (res.2[0]'(by omega)) ≤ s.rank (res.2[j]'hj) := by
            intro j
            induction j with
            | zero => intro _; exact le_refl _
            | succ j ihj =>
              intro hj
              have h1 := ihj (by omega)
              have hstep := hchain_p.step_link j hj
              have hnr := hchain_p.nonroot (res.2[j]'(by omega)) (List.getElem_mem _)
              have h2 := hs.rank_strict (res.2[j]'(by omega)) hnr
              rw [hstep] at h2
              omega
          have h0 := hmono idx hidx
          rw [hchain_p.head_eq (by omega)] at h0
          exact h0
        have := hlt_all x hmem
        omega
      refine ⟨hrx.symm, ?_, by omega⟩
      refine ⟨hchain_p.isRoot, hrx, List.nodup_cons.mpr ⟨hx_not_mem, hchain_p.nodup⟩, ?_, ?_, rfl, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hxr
        · exact hchain_p.nonroot v hv'
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hrx
        · exact hchain_p.same_root v hv'
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact (hchain_p.head_eq (by simpa using hi)).symm
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact hchain_p.step_link i (by simpa using hi)
      · intro _
        by_cases hnil : res.2 = []
        · simp only [hnil, List.getLast_singleton]
          exact hchain_p.nil_eq hnil
        · rw [List.getLast_cons hnil]
          exact hchain_p.last_link hnil

theorem ufCompress_val_and_cost {k : ℕ} (s : UFState k) (r : Fin k) (chain : List (Fin k)) :
    (ufCompress s r chain).val.rank = s.rank ∧
    (∀ u, (ufCompress s r chain).val.parent u = if u ∈ chain then r else s.parent u) ∧
    (ufCompress s r chain).cost = chain.length := by
  induction chain generalizing s with
  | nil => simp [ufCompress]
  | cons v vs ih =>
    unfold ufCompress
    simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, List.length_cons]
    obtain ⟨hrk, hpar, hcost⟩ := ih { s with parent := Function.update s.parent v r }
    refine ⟨hrk, ?_, by omega⟩
    intro u
    rw [hpar u]
    by_cases hvs : u ∈ vs
    · simp [hvs]
    · by_cases huv : u = v
      · subst huv; simp [hvs]
      · simp [hvs, huv]

/-- Path compression preserves `rank`, `rootOf`, and `UFInv`. -/
theorem ufFind_spec {k : ℕ} {s : UFState k} (hs : UFInv s) (x : Fin k) :
    let res := (ufFind s x).val
    let chain := (ufFindChain s k x).val.2
    res.1 = rootOf s x ∧
    res.2.rank = s.rank ∧
    (∀ u, res.2.parent u = if u ∈ chain then res.1 else s.parent u) ∧
    (∀ u, rootOf res.2 u = rootOf s u) ∧
    UFInv res.2 ∧
    IsParentChain s x res.1 chain ∧
    (ufFind s x).cost = 3 * chain.length + 2 := by
  obtain ⟨hroot, hchain, hcost_chain⟩ := ufFindChain_spec hs k x (by omega)
  set chRes := (ufFindChain s k x).val
  obtain ⟨hrk, hpar, hcost_comp⟩ := ufCompress_val_and_cost s chRes.1 chRes.2
  set s' := (ufCompress s chRes.1 chRes.2).val
  have hcost : (ufFind s x).cost = 3 * chRes.2.length + 2 := by
    unfold ufFind
    simp only [Comp.bind_cost', Comp.pure_cost]
    change (ufFindChain s k x).cost + (ufCompress s chRes.1 chRes.2).cost + 0 = _
    omega
  have hrk_lt : ∀ u, s'.rank u < k := by intro u; rw [hrk]; exact hs.rank_lt u
  have hrk_str : ∀ u, s'.parent u ≠ u → s'.rank u < s'.rank (s'.parent u) := by
    intro u hu
    rw [hpar u] at hu
    rw [hrk, hpar u]
    by_cases hmem : u ∈ chRes.2
    · simp only [hmem, ↓reduceIte]
      have hnr := hchain.nonroot u hmem
      have hsr := hchain.same_root u hmem
      have h1 := hs.rank_strict u hnr
      have h2 := rank_le_rank_root hs (s.parent u)
      rw [rootOf_parent hs u, hsr] at h2
      omega
    · simp only [hmem, ↓reduceIte] at hu ⊢
      exact hs.rank_strict u hu
  have hroot_eq : ∀ u, rootOf s' u = rootOf s u := by
    have haux : ∀ fuel (u : Fin k), k ≤ s.rank u + fuel →
        followParent s' fuel u = rootOf s u := by
      intro fuel
      induction fuel with
      | zero => intro u hu; have := hs.rank_lt u; omega
      | succ fuel ih =>
        intro u hu
        unfold followParent
        rw [hpar u]
        by_cases hmem : u ∈ chRes.2
        · simp only [hmem, ↓reduceIte]
          by_cases hur : chRes.1 = u
          · simp only [hur, ↓reduceIte]
            exact ((hchain.same_root u hmem).trans hur).symm
          · simp only [hur, ↓reduceIte]
            have hnr := hchain.nonroot u hmem
            have hsr := hchain.same_root u hmem
            have h1 := hs.rank_strict u hnr
            have h2 := rank_le_rank_root hs (s.parent u)
            rw [rootOf_parent hs u, hsr] at h2
            rw [ih chRes.1 (by omega)]
            rw [rootOf_of_isRoot hs hchain.isRoot, hsr]
        · simp only [hmem, ↓reduceIte]
          by_cases hup : s.parent u = u
          · simp only [hup, ↓reduceIte]
            exact (rootOf_of_isRoot hs hup).symm
          · simp only [hup, ↓reduceIte]
            have h1 := hs.rank_strict u hup
            rw [ih (s.parent u) (by omega), rootOf_parent hs u]
    intro u
    exact haux k u (by omega)
  have hinv' : UFInv s' := by
    refine ⟨hrk_lt, hrk_str, ?_, ?_⟩
    · intro u hu
      have hu_old : s.parent u = u := by
        rw [hpar u] at hu
        by_cases hmem : u ∈ chRes.2
        · simp only [hmem, ↓reduceIte] at hu
          exfalso
          have hnr := hchain.nonroot u hmem
          rw [← hu] at hnr
          exact hnr hchain.isRoot
        · simp only [hmem, ↓reduceIte] at hu
          exact hu
      rw [hrk]
      have hfilt : (Finset.univ.filter fun y : Fin k => rootOf s' y = u) =
          Finset.univ.filter fun y : Fin k => rootOf s y = u := by
        ext y; simp [hroot_eq y]
      rw [hfilt]
      exact hs.root_size u hu_old
    · intro r
      obtain ⟨W, hW1, hW2, hW3⟩ := hs.witness r
      refine ⟨W, ?_, ?_, ?_⟩
      · intro u hu; rw [hrk] at hu; exact hW1 u hu
      · intro u v huv hu hv; rw [hrk] at hu hv; exact hW2 u v huv hu hv
      · intro u hu y hy
        rw [hrk] at hu ⊢
        rw [hroot_eq y]
        exact hW3 u hu y hy
  exact ⟨hroot, hrk, hpar, hroot_eq, hinv', hchain, hcost⟩

/-! ### Link / Union Correctness -/

/-- Pure link step attaching root `b` under root `a`, optionally bumping `a`'s rank. -/
private def linkRoots {k : ℕ} (s : UFState k) (a b : Fin k) (bump : Bool) : UFState k :=
  { parent := Function.update s.parent b a
    rank := if bump then Function.update s.rank a (s.rank a + 1) else s.rank }

private theorem linkRoots_spec {k : ℕ} {s : UFState k} (hs : UFInv s)
    {a b : Fin k} (ha : s.parent a = a) (hb : s.parent b = b) (hab : a ≠ b)
    (bump : Bool)
    (hrk : if bump then s.rank b = s.rank a else s.rank b < s.rank a) :
    let s' := linkRoots s a b bump
    (∀ u, rootOf s' u = if rootOf s u = b then a else rootOf s u) ∧
    UFInv s' := by
  set s' := linkRoots s a b bump
  set Sa := Finset.univ.filter fun x : Fin k => rootOf s x = a
  set Sb := Finset.univ.filter fun x : Fin k => rootOf s x = b
  have hcomp_disj : Disjoint Sa Sb := by
    rw [Finset.disjoint_filter]
    intro x _ hxa hxb
    exact hab (hxa.symm.trans hxb)
  have hrank_a' : s'.rank a = if bump then s.rank a + 1 else s.rank a := by
    cases bump <;> simp [s', linkRoots]
  have hrank_ne_a : ∀ u, u ≠ a → s'.rank u = s.rank u := by
    intro u hu; cases bump <;> simp [s', linkRoots, Function.update_of_ne hu]
  have hrank_ge : ∀ u, s.rank u ≤ s'.rank u := by
    intro u
    by_cases hua : u = a
    · rw [hua, hrank_a']; split_ifs <;> omega
    · rw [hrank_ne_a u hua]
  have hrank_lt : ∀ u, s'.rank u < k := by
    intro u
    by_cases hua : u = a
    · rw [hua]
      cases bump with
      | false => rw [hrank_a']; simpa using hs.rank_lt a
      | true =>
        rw [hrank_a']; simp only [↓reduceIte]
        simp only [↓reduceIte] at hrk
        have hSa : 2 ^ s.rank a ≤ Sa.card := hs.root_size a ha
        have hSb : 2 ^ s.rank b ≤ Sb.card := hs.root_size b hb
        rw [hrk] at hSb
        have hunion_le : Sa.card + Sb.card ≤ k := by
          rw [← Finset.card_union_of_disjoint hcomp_disj]
          calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = k := by simp
        have hpow : 2 ^ (s.rank a + 1) ≤ k := by rw [pow_succ]; omega
        have hlt_pow : s.rank a + 1 < 2 ^ (s.rank a + 1) := Nat.lt_two_pow_self
        omega
    · rw [hrank_ne_a u hua]; exact hs.rank_lt u
  have hrank_str : ∀ u, s'.parent u ≠ u → s'.rank u < s'.rank (s'.parent u) := by
    intro u hu
    by_cases hub : u = b
    · rw [hub]
      have hpar_b : s'.parent b = a := by simp [s', linkRoots]
      rw [hpar_b, hrank_ne_a b hab.symm, hrank_a']
      cases bump with
      | false => simpa using hrk
      | true => simp only [↓reduceIte] at hrk ⊢; omega
    · have hpar_u : s'.parent u = s.parent u := by
        simp [s', linkRoots, Function.update_of_ne hub]
      rw [hpar_u] at hu ⊢
      have hua : u ≠ a := by intro h; rw [h] at hu; exact hu ha
      rw [hrank_ne_a u hua]
      have h1 := hs.rank_strict u hu
      have h2 := hrank_ge (s.parent u)
      omega
  have hroot_eq : ∀ u, rootOf s' u = if rootOf s u = b then a else rootOf s u := by
    have haux : ∀ fuel (u : Fin k), k ≤ s'.rank u + fuel →
        followParent s' fuel u = if rootOf s u = b then a else rootOf s u := by
      intro fuel
      induction fuel with
      | zero => intro u hu; have := hrank_lt u; omega
      | succ fuel ih =>
        intro u hu
        unfold followParent
        by_cases hub : u = b
        · rw [hub]
          have hpar_b : s'.parent b = a := by simp [s', linkRoots]
          rw [hpar_b]
          simp only [hab, ↓reduceIte]
          have hrb : rootOf s b = b := rootOf_of_isRoot hs hb
          rw [hrb]
          simp only [↓reduceIte]
          have hlt_ba : s'.rank b < s'.rank a := by
            have := hrank_str b (by rw [hpar_b]; exact hab)
            rwa [hpar_b] at this
          rw [hub] at hu
          rw [ih a (by omega)]
          have hra : rootOf s a = a := rootOf_of_isRoot hs ha
          rw [hra]
          simp only [hab, ↓reduceIte]
        · have hpar_u : s'.parent u = s.parent u := by
            simp [s', linkRoots, Function.update_of_ne hub]
          rw [hpar_u]
          by_cases hur : s.parent u = u
          · simp only [hur, ↓reduceIte]
            have hru : rootOf s u = u := rootOf_of_isRoot hs hur
            rw [hru]
            simp only [hub, ↓reduceIte]
          · simp only [hur, ↓reduceIte]
            have hlt_u : s'.rank u < s'.rank (s.parent u) := by
              have := hrank_str u (by rw [hpar_u]; exact hur)
              rwa [hpar_u] at this
            rw [ih (s.parent u) (by omega), rootOf_parent hs u]
    intro u
    exact haux k u (by omega)
  have hrank_root_ge : ∀ x, s.rank (rootOf s x) ≤ s'.rank (rootOf s' x) := by
    intro x
    rw [hroot_eq x]
    split_ifs with hxb
    · rw [hxb, hrank_a']
      cases bump with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrk ⊢; omega
      | true => simp only [↓reduceIte] at hrk ⊢; omega
    · exact hrank_ge (rootOf s x)
  have hinv' : UFInv s' := by
    refine ⟨hrank_lt, hrank_str, ?_, ?_⟩
    · intro u hu
      have hub : u ≠ b := by
        intro h
        rw [h] at hu
        have : s'.parent b = a := by simp [s', linkRoots]
        exact hab (this.symm.trans hu)
      have hu_old : s.parent u = u := by
        have : s'.parent u = s.parent u := by simp [s', linkRoots, Function.update_of_ne hub]
        rwa [this] at hu
      by_cases hua : u = a
      · rw [hua]
        have hfilt : (Finset.univ.filter fun x : Fin k => rootOf s' x = a) = Sa ∪ Sb := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Sa, Sb, hroot_eq x]
          by_cases hxb : rootOf s x = b
          · simp [hxb]
          · simp [hxb]
        rw [hfilt, Finset.card_union_of_disjoint hcomp_disj, hrank_a']
        have hSa : 2 ^ s.rank a ≤ Sa.card := hs.root_size a ha
        have hSb : 2 ^ s.rank b ≤ Sb.card := hs.root_size b hb
        cases bump with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true =>
          simp only [↓reduceIte] at hrk ⊢
          rw [hrk] at hSb
          rw [pow_succ]; omega
      · have hfilt : (Finset.univ.filter fun x : Fin k => rootOf s' x = u) =
            Finset.univ.filter fun x : Fin k => rootOf s x = u := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hroot_eq x]
          by_cases hxb : rootOf s x = b
          · simp only [hxb, ↓reduceIte]
            exact ⟨fun h => absurd h.symm hua, fun h => absurd h.symm hub⟩
          · simp only [hxb, ↓reduceIte]
        rw [hfilt, hrank_ne_a u hua]
        exact hs.root_size u hu_old
    · intro r
      obtain ⟨W, hW1, hW2, hW3⟩ := hs.witness r
      by_cases hnew : bump = true ∧ r = s.rank a + 1
      · rcases hnew with ⟨hbump, rfl⟩
        subst hbump
        simp only [↓reduceIte] at hrk
        refine ⟨Function.update W a (Sa ∪ Sb), ?_, ?_, ?_⟩
        · intro u hu
          by_cases hua : u = a
          · rw [hua, Function.update_self, Finset.card_union_of_disjoint hcomp_disj]
            have hSa : 2 ^ s.rank a ≤ Sa.card := hs.root_size a ha
            have hSb : 2 ^ s.rank b ≤ Sb.card := hs.root_size b hb
            rw [hrk] at hSb
            rw [pow_succ]; omega
          · rw [Function.update_of_ne hua]
            rw [hrank_ne_a u hua] at hu
            exact hW1 u hu
        · intro u v huv hu hv
          by_cases hua : u = a
          · have hva : v ≠ a := by rw [← hua]; exact huv.symm
            rw [hua, Function.update_self, Function.update_of_ne hva]
            rw [hrank_ne_a v hva] at hv
            rw [Finset.disjoint_left]
            intro x hx hxv
            have hx_rk : s.rank a + 1 ≤ s.rank (rootOf s x) := hW3 v hv x hxv
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sa, Sb] at hx
            rcases hx with hxa | hxb
            · rw [hxa] at hx_rk; omega
            · rw [hxb, hrk] at hx_rk; omega
          · by_cases hva : v = a
            · rw [hva, Function.update_self, Function.update_of_ne hua]
              rw [hrank_ne_a u hua] at hu
              rw [Finset.disjoint_right]
              intro x hx hxu
              have hx_rk : s.rank a + 1 ≤ s.rank (rootOf s x) := hW3 u hu x hxu
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sa, Sb] at hx
              rcases hx with hxa | hxb
              · rw [hxa] at hx_rk; omega
              · rw [hxb, hrk] at hx_rk; omega
            · rw [Function.update_of_ne hua, Function.update_of_ne hva]
              rw [hrank_ne_a u hua] at hu
              rw [hrank_ne_a v hva] at hv
              exact hW2 u v huv hu hv
        · intro u hu x hx
          by_cases hua : u = a
          · rw [hua, Function.update_self] at hx
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sa, Sb] at hx
            have hrx' : rootOf s' x = a := by
              rw [hroot_eq x]
              rcases hx with hxa | hxb
              · simp [hxa, hab]
              · simp [hxb]
            rw [hrx', hrank_a']; simp
          · rw [Function.update_of_ne hua] at hx
            rw [hrank_ne_a u hua] at hu
            exact le_trans (hW3 u hu x hx) (hrank_root_ge x)
      · have hrk_iff : ∀ u, r ≤ s'.rank u → r ≤ s.rank u := by
          intro u hu
          by_cases hua : u = a
          · rw [hua, hrank_a'] at hu
            rw [hua]
            cases hbp : bump
            · simpa [hbp] using hu
            · simp only [hbp, ↓reduceIte] at hu
              have hne : r ≠ s.rank a + 1 := fun h => hnew ⟨hbp, h⟩
              omega
          · rwa [hrank_ne_a u hua] at hu
        refine ⟨W, ?_, ?_, ?_⟩
        · intro u hu; exact hW1 u (hrk_iff u hu)
        · intro u v huv hu hv; exact hW2 u v huv (hrk_iff u hu) (hrk_iff v hv)
        · intro u hu x hx
          exact le_trans (hW3 u (hrk_iff u hu) x hx) (hrank_root_ge x)
  exact ⟨hroot_eq, hinv'⟩

private theorem ufLink_spec {k : ℕ} {s : UFState k} (hs : UFInv s)
    {rx ry : Fin k} (hrx : s.parent rx = rx) (hry : s.parent ry = ry) :
    let s' := (ufLink s rx ry).val
    UFInv s' ∧
    (∀ a b, rootOf s' a = rootOf s' b ↔
      rootOf s a = rootOf s b ∨
      (rootOf s a = rx ∧ rootOf s b = ry) ∨
      (rootOf s a = ry ∧ rootOf s b = rx)) := by
  have hmerge_iff : ∀ (rA rB : Fin k) (s' : UFState k),
      (rA = rx ∧ rB = ry ∨ rA = ry ∧ rB = rx) →
      (∀ u, rootOf s' u = if rootOf s u = rB then rA else rootOf s u) →
      ∀ a b, rootOf s' a = rootOf s' b ↔
        rootOf s a = rootOf s b ∨
        (rootOf s a = rx ∧ rootOf s b = ry) ∨
        (rootOf s a = ry ∧ rootOf s b = rx) := by
    intro rA rB s' hAB hrt a b
    rw [hrt a, hrt b]
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split_ifs with ha hb hb
      · simp [ha, hb]
      · constructor
        · intro h; exact Or.inr (Or.inr ⟨ha, h.symm⟩)
        · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact absurd (h.symm.trans ha) hb
          · exact absurd h2 hb
          · exact h2.symm
      · constructor
        · intro h; exact Or.inr (Or.inl ⟨h, hb⟩)
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact absurd (h.trans hb) ha
          · exact h1
          · exact absurd h1 ha
      · constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd h2 hb
          · exact absurd h1 ha
    · split_ifs with ha hb hb
      · simp [ha, hb]
      · constructor
        · intro h; exact Or.inr (Or.inl ⟨ha, h.symm⟩)
        · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
          · exact absurd (h.symm.trans ha) hb
          · exact h2.symm
          · exact absurd h2 hb
      · constructor
        · intro h; exact Or.inr (Or.inr ⟨h, hb⟩)
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact absurd (h.trans hb) ha
          · exact absurd h1 ha
          · exact h1
      · constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
          · exact h
          · exact absurd h1 ha
          · exact absurd h2 hb
  unfold ufLink
  simp only [Comp.bind_val', Comp.emit_val]
  by_cases hsame : rx = ry
  · simp only [hsame, decide_true, ↓reduceIte, Comp.pure_val]
    refine ⟨hs, fun a b => ?_⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact h
      · exact ha.trans hb.symm
      · exact ha.trans hb.symm
  · simp only [hsame, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
    by_cases hlt1 : s.rank rx < s.rank ry
    · simp only [hlt1, decide_true, ↓reduceIte, Comp.emit_val]
      have ⟨hroot', hinv'⟩ := linkRoots_spec hs hry hrx (Ne.symm hsame) false (by simpa using hlt1)
      exact ⟨hinv', hmerge_iff ry rx _ (Or.inr ⟨rfl, rfl⟩) hroot'⟩
    · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
      by_cases hlt2 : s.rank ry < s.rank rx
      · simp only [hlt2, decide_true, ↓reduceIte, Comp.emit_val]
        have ⟨hroot', hinv'⟩ := linkRoots_spec hs hrx hry hsame false (by simpa using hlt2)
        exact ⟨hinv', hmerge_iff rx ry _ (Or.inl ⟨rfl, rfl⟩) hroot'⟩
      · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
        have heq_rk : s.rank ry = s.rank rx := by omega
        have ⟨hroot', hinv'⟩ := linkRoots_spec hs hrx hry hsame true (by simpa using heq_rk)
        exact ⟨hinv', hmerge_iff rx ry _ (Or.inl ⟨rfl, rfl⟩) hroot'⟩

/-- `ufUnion` preserves `UFInv` and merges exactly the components of `x` and `y`. -/
theorem ufUnion_spec {k : ℕ} {s : UFState k} (hs : UFInv s) (x y : Fin k) :
    let s' := (ufUnion s x y).val
    UFInv s' ∧
    (∀ a b, rootOf s' a = rootOf s' b ↔
      rootOf s a = rootOf s b ∨
      (rootOf s a = rootOf s x ∧ rootOf s b = rootOf s y) ∨
      (rootOf s a = rootOf s y ∧ rootOf s b = rootOf s x)) := by
  obtain ⟨hr1, _, _, hroot1, hinv1, _, _⟩ := ufFind_spec hs x
  set s1 := (ufFind s x).val.2
  set rx := (ufFind s x).val.1
  obtain ⟨hr2, _, _, hroot2, hinv2, _, _⟩ := ufFind_spec hinv1 y
  set s2 := (ufFind s1 y).val.2
  set ry := (ufFind s1 y).val.1
  have hroot2_eq : ∀ u, rootOf s2 u = rootOf s u := fun u => (hroot2 u).trans (hroot1 u)
  have hrx_root : s2.parent rx = rx := by
    have : rootOf s2 x = rx := by rw [hroot2_eq x, hr1]
    rw [← this]; exact rootOf_isRoot hinv2 x
  have hry_root : s2.parent ry = ry := by
    have : rootOf s2 y = ry := by rw [hroot2 y, hr2]
    rw [← this]; exact rootOf_isRoot hinv2 y
  have hlink := ufLink_spec hinv2 hrx_root hry_root
  unfold ufUnion
  simp only [Comp.bind_val']
  refine ⟨hlink.1, fun a b => ?_⟩
  rw [hlink.2 a b, hroot2_eq a, hroot2_eq b, hr1, hr2, hroot1 y]

/-! ### Exact Connected-Component Equivalence Relation -/

/-- The equivalence relation generated by all `union` operations in `ops`. -/
def ufEquiv {k : ℕ} (ops : List (UFOp k)) : Fin k → Fin k → Prop :=
  Relation.EqvGen fun a b => UFOp.union a b ∈ ops

private theorem eqvGen_mono' {α : Type*} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → S a b) {a b : α} (h : Relation.EqvGen R a b) :
    Relation.EqvGen S a b := by
  induction h with
  | rel u v huv => exact Relation.EqvGen.rel u v (hRS u v huv)
  | refl u => exact Relation.EqvGen.refl u
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem eqvGen_add_edge {α : Type*} (R : α → α → Prop) (x y : α)
    (hEquiv : Equivalence R) :
    ∀ a b, Relation.EqvGen (fun u v => R u v ∨ (u = x ∧ v = y)) a b ↔
      R a b ∨ (R a x ∧ R b y) ∨ (R a y ∧ R b x) := by
  let S : α → α → Prop := fun a b => R a b ∨ (R a x ∧ R b y) ∨ (R a y ∧ R b x)
  have hS_refl : ∀ a, S a a := fun a => Or.inl (hEquiv.refl a)
  have hS_symm : ∀ {a b}, S a b → S b a := by
    intro a b hab
    rcases hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hEquiv.symm h)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  have hS_trans : ∀ {a b c}, S a b → S b c → S a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hbc with h2 | ⟨h2b, h2c⟩ | ⟨h2b, h2c⟩
    · exact Or.inl (hEquiv.trans h1 h2)
    · exact Or.inr (Or.inl ⟨hEquiv.trans h1 h2b, h2c⟩)
    · exact Or.inr (Or.inr ⟨hEquiv.trans h1 h2b, h2c⟩)
    · exact Or.inr (Or.inl ⟨h1a, hEquiv.trans (hEquiv.symm h2) h1b⟩)
    · exact Or.inr (Or.inl ⟨h1a, h2c⟩)
    · exact Or.inl (hEquiv.trans h1a (hEquiv.symm h2c))
    · exact Or.inr (Or.inr ⟨h1a, hEquiv.trans (hEquiv.symm h2) h1b⟩)
    · exact Or.inl (hEquiv.trans h1a (hEquiv.symm h2c))
    · exact Or.inr (Or.inr ⟨h1a, h2c⟩)
  intro a b
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with hR | ⟨rfl, rfl⟩
      · exact Or.inl hR
      · exact Or.inr (Or.inl ⟨hEquiv.refl _, hEquiv.refl _⟩)
    | refl u => exact hS_refl u
    | symm _ _ _ ih => exact hS_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact hS_trans ih1 ih2
  · intro h
    rcases h with hR | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Relation.EqvGen.rel _ _ (Or.inl hR)
    · exact Relation.EqvGen.trans _ x _
        (Relation.EqvGen.rel _ _ (Or.inl h1))
        (Relation.EqvGen.trans _ y _
          (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h2))))
    · exact Relation.EqvGen.trans _ y _
        (Relation.EqvGen.rel _ _ (Or.inl h1))
        (Relation.EqvGen.trans _ x _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl h2))))

private theorem ufRunFrom_spec {k : ℕ} (s : UFState k) (hs : UFInv s)
    (ops : List (UFOp k)) :
    let res := (ufRunFrom s ops).val
    UFInv res.1 ∧
    (∀ a b, rootOf res.1 a = rootOf res.1 b ↔
      Relation.EqvGen (fun u v => rootOf s u = rootOf s v ∨ UFOp.union u v ∈ ops) a b) := by
  induction ops generalizing s with
  | nil =>
    simp only [ufRunFrom, Comp.pure_val]
    refine ⟨hs, fun a b => ?_⟩
    constructor
    · intro h; exact Relation.EqvGen.rel _ _ (Or.inl h)
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with h | h
        · exact h
        · exact False.elim (List.not_mem_nil h)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | cons op rest ih =>
    unfold ufRunFrom
    simp only [Comp.bind_val', Comp.pure_val]
    cases op with
    | find x =>
      obtain ⟨_, _, _, hroot, hinv', _, _⟩ := ufFind_spec hs x
      have hstep_s : (ufStep s (.find x)).val.2 = (ufFind s x).val.2 := rfl
      rw [hstep_s]
      obtain ⟨hinv_f, hrel_f⟩ := ih _ hinv'
      refine ⟨hinv_f, fun a b => ?_⟩
      rw [hrel_f a b]
      have hEq : (fun u v => rootOf (ufFind s x).val.2 u = rootOf (ufFind s x).val.2 v ∨
          UFOp.union u v ∈ rest) =
          (fun u v => rootOf s u = rootOf s v ∨ UFOp.union u v ∈ UFOp.find x :: rest) := by
        funext u v
        simp [hroot u, hroot v]
      rw [hEq]
    | union x y =>
      obtain ⟨hinv', hmerge⟩ := ufUnion_spec hs x y
      have hstep_s : (ufStep s (.union x y)).val.2 = (ufUnion s x y).val := rfl
      rw [hstep_s]
      obtain ⟨hinv_f, hrel_f⟩ := ih _ hinv'
      refine ⟨hinv_f, fun a b => ?_⟩
      rw [hrel_f a b]
      have hR_eqv : Equivalence (fun u v : Fin k => rootOf s u = rootOf s v) :=
        ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      constructor
      · intro h
        induction h with
        | rel u v huv =>
          rcases huv with h1 | h2
          · rw [hmerge u v] at h1
            have hadd := (eqvGen_add_edge (fun p q => rootOf s p = rootOf s q) x y hR_eqv u v).mpr h1
            refine eqvGen_mono' ?_ hadd
            intro p q hpq
            rcases hpq with hpq | ⟨rfl, rfl⟩
            · exact Or.inl hpq
            · exact Or.inr (List.mem_cons_self ..)
          · exact Relation.EqvGen.rel _ _ (Or.inr (List.mem_cons_of_mem _ h2))
        | refl u => exact Relation.EqvGen.refl u
        | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      · intro h
        induction h with
        | rel u v huv =>
          rcases huv with h1 | h2
          · exact Relation.EqvGen.rel _ _ (Or.inl ((hmerge u v).mpr (Or.inl h1)))
          · rcases List.mem_cons.mp h2 with heq | hmem
            · cases heq
              exact Relation.EqvGen.rel _ _ (Or.inl ((hmerge x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            · exact Relation.EqvGen.rel _ _ (Or.inr hmem)
        | refl u => exact Relation.EqvGen.refl u
        | symm _ _ _ ih' => exact Relation.EqvGen.symm _ _ ih'
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Correctness of `ufRunOps`: the final forest satisfies `UFInv` and partitions
`Fin k` into the exact connected components generated by all executed `union`s. -/
theorem ufRunOps_correct (k : ℕ) (ops : List (UFOp k)) :
    UFInv (ufRunOps k ops).val.1 ∧
    (∀ a b : Fin k,
      rootOf (ufRunOps k ops).val.1 a = rootOf (ufRunOps k ops).val.1 b ↔
      ufEquiv ops a b) := by
  unfold ufRunOps
  simp only [Comp.bind_val']
  obtain ⟨hinv, hrel⟩ := ufRunFrom_spec (ufInit k).val (ufInit_inv k) ops
  refine ⟨hinv, fun a b => ?_⟩
  rw [hrel a b]
  unfold ufEquiv
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with h1 | h2
      · rw [ufInit_rootOf k u, ufInit_rootOf k v] at h1
        subst h1; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ h2
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    exact eqvGen_mono' (fun _ _ huv => Or.inr huv) h

/-! ### Three-Band Potential Analysis (Lemma 3.6) -/

/-- Upper band boundary `b₃ = 1 + L(k)`. -/
def ufB3 (k : ℕ) : ℕ := 1 + L k

/-- Second band boundary `b₂ = ⌈log₂(b₃ + 1)⌉`. -/
def ufB2 (k : ℕ) : ℕ := Nat.clog 2 (ufB3 k + 1)

/-- First band boundary `b₁ = ⌈log₂(b₂ + 1)⌉`. -/
def ufB1 (k : ℕ) : ℕ := Nat.clog 2 (ufB2 k + 1)

private theorem add_one_le_two_pow (n : ℕ) (hn : 2 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem ufB1_le_ufB2 (k : ℕ) (hk : 1 ≤ k) : ufB1 k ≤ ufB2 k := by
  have hL : 2 ≤ L k := L_ge_two k hk
  have hb3 : 3 ≤ ufB3 k := by unfold ufB3; omega
  have hb2 : 2 ≤ ufB2 k := by
    unfold ufB2
    have h1 : 2 < ufB3 k + 1 := by omega
    have h2 : 1 < Nat.clog 2 (ufB3 k + 1) := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]; simpa using h1
    omega
  unfold ufB1
  exact Nat.clog_le_of_le_pow (add_one_le_two_pow (ufB2 k) hb2)

theorem ufB2_le_ufB3 (k : ℕ) (hk : 1 ≤ k) : ufB2 k ≤ ufB3 k := by
  have hL : 2 ≤ L k := L_ge_two k hk
  have hb3 : 2 ≤ ufB3 k := by unfold ufB3; omega
  unfold ufB2
  exact Nat.clog_le_of_le_pow (add_one_le_two_pow (ufB3 k) hb3)

theorem ufB3_le_two_pow_ufB2 (k : ℕ) : ufB3 k ≤ 2 ^ ufB2 k := by
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (ufB3 k + 1)
  unfold ufB2; omega

theorem ufB2_le_two_pow_ufB1 (k : ℕ) : ufB2 k ≤ 2 ^ ufB1 k := by
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (ufB2 k + 1)
  unfold ufB1; omega

theorem ufB1_le_ten_tau (k : ℕ) : (ufB1 k : ℝ) ≤ 10 * tau k := by
  have hle : ufB1 k ≤ Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) := by
    unfold ufB1 ufB2 ufB3
    have h1 : 1 + L k + 1 = L k + 2 := by omega
    rw [h1]
    exact Nat.clog_mono_right 2 (by omega)
  have hcast : (ufB1 k : ℝ) ≤ (Nat.clog 2 (Nat.clog 2 (L k + 2) + 2) : ℝ) := by
    exact_mod_cast hle
  exact hcast.trans (clog_clog_L_le_tau k)

theorem rank_lt_ufB3 {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k) (u : Fin k) :
    s.rank u < ufB3 k := by
  have hlog := rank_le_log hs hk u
  have hle : Nat.log 2 k ≤ L k := by
    unfold L
    have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    by_contra hgt
    push Not at hgt
    have h3 : k + 2 ≤ 2 ^ Nat.clog 2 (k + 2) := Nat.le_pow_clog (by norm_num) (k + 2)
    have h4 : 2 ^ Nat.clog 2 (k + 2) ≤ 2 ^ Nat.log 2 k :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold ufB3; omega

/-- Which of the three bands `[0, b₁)`, `[b₁, b₂)`, `[b₂, b₃)` contains rank `r`. -/
def ufBand (k r : ℕ) : ℕ :=
  if r < ufB1 k then 0
  else if r < ufB2 k then 1
  else 2

/-- Upper endpoint of band `b ∈ {0, 1, 2}`. -/
def ufBandTop (k b : ℕ) : ℕ :=
  if b = 0 then ufB1 k
  else if b = 1 then ufB2 k
  else ufB3 k

theorem ufBand_mono {k r1 r2 : ℕ} (hk : 1 ≤ k) (h : r1 ≤ r2) :
    ufBand k r1 ≤ ufBand k r2 := by
  have h12 := ufB1_le_ufB2 k hk
  unfold ufBand
  split_ifs <;> omega

theorem ufBand_le_two (k r : ℕ) : ufBand k r ≤ 2 := by
  unfold ufBand; split_ifs <;> omega

theorem rank_lt_bandTop {k r : ℕ} (hk : 1 ≤ k) (hr : r < ufB3 k) :
    r < ufBandTop k (ufBand k r) := by
  have h12 := ufB1_le_ufB2 k hk
  by_cases h1 : r < ufB1 k
  · simp [ufBand, ufBandTop, h1]
  · by_cases h2 : r < ufB2 k
    · simp [ufBand, ufBandTop, h1, h2]
    · simp [ufBand, ufBandTop, h1, h2, hr]

/-- Per-vertex spent compression credit:
`0` for a root, `rank (parent u)` while `parent u` stays in `u`'s band,
and `bandTop(band(rank u))` once `parent u` escapes `u`'s band. -/
def ufSpent {k : ℕ} (s : UFState k) (u : Fin k) : ℕ :=
  if s.parent u = u then 0
  else if ufBand k (s.rank u) = ufBand k (s.rank (s.parent u)) then
    s.rank (s.parent u)
  else
    ufBandTop k (ufBand k (s.rank u))

/-- Total spent compression potential across all `k` items. -/
def ufPotential {k : ℕ} (s : UFState k) : ℕ :=
  ∑ u : Fin k, ufSpent s u

theorem ufPotential_init (k : ℕ) : ufPotential (ufInit k).val = 0 := by
  unfold ufPotential ufSpent ufInit
  simp

theorem ufSpent_le_bandTop {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k) (u : Fin k) :
    ufSpent s u ≤ ufBandTop k (ufBand k (s.rank u)) := by
  unfold ufSpent
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · rw [h2]
    exact (rank_lt_bandTop hk (rank_lt_ufB3 hs hk (s.parent u))).le
  · exact le_refl _

/-- Upper bound on the potential in any valid state: `Φ(s) ≤ k * b₁ + 2 * k`. -/
theorem ufPotential_le {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k) :
    ufPotential s ≤ k * ufB1 k + 2 * k := by
  unfold ufPotential
  let S0 := Finset.univ.filter fun u : Fin k => ufBand k (s.rank u) = 0
  let S1 := Finset.univ.filter fun u : Fin k => ufBand k (s.rank u) = 1
  let S2 := Finset.univ.filter fun u : Fin k => ufBand k (s.rank u) = 2
  have hsum_le : (∑ u : Fin k, ufSpent s u) ≤
      ∑ u : Fin k, ufBandTop k (ufBand k (s.rank u)) :=
    Finset.sum_le_sum fun u _ => ufSpent_le_bandTop hs hk u
  have hsplit : (∑ u : Fin k, ufBandTop k (ufBand k (s.rank u))) =
      S0.card * ufB1 k + S1.card * ufB2 k + S2.card * ufB3 k := by
    have hpt : ∀ u : Fin k, ufBandTop k (ufBand k (s.rank u)) =
        (if ufBand k (s.rank u) = 0 then ufB1 k else 0) +
        (if ufBand k (s.rank u) = 1 then ufB2 k else 0) +
        (if ufBand k (s.rank u) = 2 then ufB3 k else 0) := by
      intro u
      have hb := ufBand_le_two k (s.rank u)
      unfold ufBandTop
      interval_cases (ufBand k (s.rank u)) <;> simp
    simp_rw [hpt, Finset.sum_add_distrib]
    simp [S0, S1, S2, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
  have hS0 : S0.card ≤ k := by
    calc S0.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  have hS1 : S1.card ≤ k / 2 ^ ufB1 k := by
    have hsub : S1 ⊆ Finset.univ.filter fun u : Fin k => ufB1 k ≤ s.rank u := by
      intro u hu
      have hb := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      unfold ufBand at hb
      split_ifs at hb with h1 h2 <;> omega
    exact (Finset.card_le_card hsub).trans (card_rank_ge_le hs (ufB1 k))
  have hS2 : S2.card ≤ k / 2 ^ ufB2 k := by
    have hsub : S2 ⊆ Finset.univ.filter fun u : Fin k => ufB2 k ≤ s.rank u := by
      intro u hu
      have hb := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      unfold ufBand at hb
      split_ifs at hb with h1 h2 <;> omega
    exact (Finset.card_le_card hsub).trans (card_rank_ge_le hs (ufB2 k))
  have hterm0 : S0.card * ufB1 k ≤ k * ufB1 k := Nat.mul_le_mul_right _ hS0
  have hterm1 : S1.card * ufB2 k ≤ k := by
    calc S1.card * ufB2 k ≤ (k / 2 ^ ufB1 k) * ufB2 k := Nat.mul_le_mul_right _ hS1
      _ ≤ (k / 2 ^ ufB1 k) * 2 ^ ufB1 k := Nat.mul_le_mul_left _ (ufB2_le_two_pow_ufB1 k)
      _ ≤ k := Nat.div_mul_le_self k (2 ^ ufB1 k)
  have hterm2 : S2.card * ufB3 k ≤ k := by
    calc S2.card * ufB3 k ≤ (k / 2 ^ ufB2 k) * ufB3 k := Nat.mul_le_mul_right _ hS2
      _ ≤ (k / 2 ^ ufB2 k) * 2 ^ ufB2 k := Nat.mul_le_mul_left _ (ufB3_le_two_pow_ufB2 k)
      _ ≤ k := Nat.div_mul_le_self k (2 ^ ufB2 k)
  calc (∑ u : Fin k, ufSpent s u)
      ≤ S0.card * ufB1 k + S1.card * ufB2 k + S2.card * ufB3 k := by rw [← hsplit]; exact hsum_le
    _ ≤ k * ufB1 k + k + k := by omega
    _ = k * ufB1 k + 2 * k := by omega

/-- Linking two roots never decreases the spent potential. -/
private theorem ufPotential_linkRoots_ge {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k)
    {a b : Fin k} (ha : s.parent a = a) (hb : s.parent b = b) (_hab : a ≠ b)
    (bump : Bool) :
    ufPotential s ≤ ufPotential (linkRoots s a b bump) := by
  set s' := linkRoots s a b bump
  unfold ufPotential
  apply Finset.sum_le_sum
  intro u _
  by_cases hua : u = a
  · rw [hua]; unfold ufSpent; simp [ha]
  · by_cases hub : u = b
    · rw [hub]; unfold ufSpent; simp [hb]
    · have hpar_u : s'.parent u = s.parent u := by
        simp [s', linkRoots, Function.update_of_ne hub]
      have hrk_u : s'.rank u = s.rank u := by
        cases bump <;> simp [s', linkRoots, Function.update_of_ne hua]
      have hrk_p : s.rank (s.parent u) ≤ s'.rank (s.parent u) := by
        by_cases hpa : s.parent u = a
        · rw [hpa]; cases bump <;> simp [s', linkRoots]
        · cases bump <;> simp [s', linkRoots, Function.update_of_ne hpa]
      unfold ufSpent
      rw [hpar_u, hrk_u]
      split_ifs with hroot hsame1 hsame2
      · exact le_refl _
      · exact hrk_p
      · rw [hsame1]
        exact (rank_lt_bandTop hk (rank_lt_ufB3 hs hk (s.parent u))).le
      · exfalso
        have hlt := hs.rank_strict u hroot
        have hb1 := ufBand_mono hk hlt.le
        have hb2 := ufBand_mono hk hrk_p
        omega
      · exact le_refl _

/-- Count of band jumps along a non-decreasing sequence in `{0, 1, 2}` is at most `2`. -/
private theorem count_band_jumps_le_two (f : ℕ → ℕ) (hmono : ∀ i, f i ≤ f (i + 1))
    (hle2 : ∀ i, f i ≤ 2) (n : ℕ) :
    ((Finset.range n).filter fun i => f i < f (i + 1)).card ≤ 2 := by
  have h0_le : ∀ m, f 0 ≤ f m := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ t iht => exact iht.trans (hmono t)
  have hsum : ((Finset.range n).filter fun i => f i < f (i + 1)).card ≤ f n - f 0 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      have hm_le : f m ≤ f (m + 1) := hmono m
      have h0m : f 0 ≤ f m := h0_le m
      by_cases hlt : f m < f (m + 1)
      · simp only [hlt, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · simp only [hlt, ↓reduceIte]
        omega
  have := hle2 n
  omega

/-- Key amortized bound for `ufFind`: every edge on the chain except at most `3`
(the last edge and at most `2` cross-band edges) strictly increases `ufSpent`. -/
theorem ufFind_potential_bound {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k) (x : Fin k) :
    (ufFindChain s k x).val.2.length + ufPotential s ≤ 3 + ufPotential (ufFind s x).val.2 := by
  obtain ⟨_, hrk, hpar, _, _, hchain, _⟩ := ufFind_spec hs x
  set r := (ufFind s x).val.1
  set s' := (ufFind s x).val.2
  set chain := (ufFindChain s k x).val.2
  set m := chain.length
  have hmono_all : ∀ u : Fin k, ufSpent s u ≤ ufSpent s' u := by
    intro u
    by_cases hmem : u ∈ chain
    · have hnr : s.parent u ≠ u := hchain.nonroot u hmem
      have hpar' : s'.parent u = r := by rw [hpar u]; simp [hmem]
      have hru : r ≠ u := by intro hur; rw [← hur] at hnr; exact hnr hchain.isRoot
      have hrank_lt1 : s.rank u < s.rank (s.parent u) := hs.rank_strict u hnr
      have hrank_le2 : s.rank (s.parent u) ≤ s.rank r := by
        have h := rank_le_rank_root hs (s.parent u)
        rw [rootOf_parent hs u, hchain.same_root u hmem] at h
        exact h
      unfold ufSpent
      rw [hpar', hrk]
      simp only [hnr, hru, ↓reduceIte]
      have hb1 := ufBand_mono hk hrank_lt1.le
      have hb2 := ufBand_mono hk hrank_le2
      split_ifs with h1 h2
      · exact hrank_le2
      · rw [h1]; exact (rank_lt_bandTop hk (rank_lt_ufB3 hs hk (s.parent u))).le
      · exfalso; omega
      · exact le_refl _
    · unfold ufSpent
      rw [hpar u]; simp [hmem, hrk]
  by_cases hm3 : m ≤ 3
  · have hsum : ufPotential s ≤ ufPotential s' :=
      Finset.sum_le_sum fun u _ => hmono_all u
    omega
  push Not at hm3
  let f : ℕ → ℕ := fun i =>
    if hi : i < m then ufBand k (s.rank (chain[i]'hi)) else 2
  have hf_mono : ∀ i, f i ≤ f (i + 1) := by
    intro i
    dsimp only [f]
    by_cases h1 : i + 1 < m
    · have h0 : i < m := by omega
      simp only [h0, h1, ↓reduceDIte]
      have hstep := hchain.step_link i h1
      have hnr := hchain.nonroot (chain[i]'h0) (List.getElem_mem h0)
      have hlt := hs.rank_strict (chain[i]'h0) hnr
      rw [hstep] at hlt
      exact ufBand_mono hk hlt.le
    · split_ifs
      · exact ufBand_le_two k _
      · exact le_refl _
  have hf_le2 : ∀ i, f i ≤ 2 := by
    intro i; dsimp only [f]; split_ifs
    · exact ufBand_le_two k _
    · exact le_refl _
  let cross := (Finset.range (m - 1)).filter fun i => f i < f (i + 1)
  let same := (Finset.range (m - 1)).filter fun i => ¬ (f i < f (i + 1))
  have hcross_le : cross.card ≤ 2 := count_band_jumps_le_two f hf_mono hf_le2 (m - 1)
  have hpart : cross.card + same.card = m - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range (m - 1))
      (p := fun i => f i < f (i + 1))
    simpa [cross, same] using this
  have hstrict_same : ∀ (i : ℕ) (hi : i ∈ same),
      let hlt : i < m := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
      ufSpent s (chain[i]'hlt) + 1 ≤ ufSpent s' (chain[i]'hlt) := by
    intro i hi
    have hi_lt : i < m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hnotlt : ¬ (f i < f (i + 1)) := (Finset.mem_filter.mp hi).2
    have h0 : i < m := by omega
    have h1 : i + 1 < m := by omega
    have hfeq : f i = f (i + 1) := le_antisymm (hf_mono i) (not_lt.mp hnotlt)
    dsimp only [f] at hfeq
    simp only [h0, h1, ↓reduceDIte] at hfeq
    set v := chain[i]'h0
    set w := chain[i + 1]'h1
    have hstep : s.parent v = w := hchain.step_link i h1
    have hv_mem : v ∈ chain := List.getElem_mem h0
    have hw_mem : w ∈ chain := List.getElem_mem h1
    have hvnr : s.parent v ≠ v := hchain.nonroot v hv_mem
    have hwnr : s.parent w ≠ w := hchain.nonroot w hw_mem
    have hv_par' : s'.parent v = r := by rw [hpar v]; simp [hv_mem]
    have hrv : r ≠ v := by intro hvr; rw [← hvr] at hvnr; exact hvnr hchain.isRoot
    have hwv : w ≠ v := by rw [← hstep]; exact hvnr
    have hrk_w_lt_r : s.rank w < s.rank r := by
      have h1' := hs.rank_strict w hwnr
      have h2' := rank_le_rank_root hs (s.parent w)
      rw [rootOf_parent hs w, hchain.same_root w hw_mem] at h2'
      omega
    change ufSpent s v + 1 ≤ ufSpent s' v
    unfold ufSpent
    rw [hstep, hv_par', hrk]
    simp only [hwv, hrv, hfeq, ↓reduceIte]
    split_ifs
    · omega
    · exact rank_lt_bandTop hk (rank_lt_ufB3 hs hk w)
  let V : Finset (Fin k) := same.attach.image fun i =>
    chain[i.1]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp i.2).1; omega)
  have hV_card : V.card = same.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      ext
      exact (List.Nodup.getElem_inj_iff hchain.nodup).mp hab
  have hV_gain : ∀ u ∈ V, ufSpent s u + 1 ≤ ufSpent s' u := by
    intro u hu
    obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hu
    exact hstrict_same i hi
  have hsum_gain : V.card + ufPotential s ≤ ufPotential s' := by
    unfold ufPotential
    have h1 : (∑ u : Fin k, ((if u ∈ V then 1 else 0) + ufSpent s u)) ≤
        ∑ u : Fin k, ufSpent s' u := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : u ∈ V
      · simp only [hu, ↓reduceIte]; have := hV_gain u hu; omega
      · simp only [hu, ↓reduceIte, zero_add]; exact hmono_all u
    rw [Finset.sum_add_distrib] at h1
    have hcard_eq : (∑ u : Fin k, if u ∈ V then (1 : ℕ) else 0) = V.card := by
      simp
    rw [hcard_eq] at h1
    exact h1
  omega

/-- Amortized cost bound for a single `ufFind`. -/
theorem ufFind_amortized {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k) (x : Fin k) :
    (ufFind s x).cost + 3 * ufPotential s ≤ 11 + 3 * ufPotential (ufFind s x).val.2 := by
  have hcost := (ufFind_spec hs x).2.2.2.2.2.2
  have hpot := ufFind_potential_bound hs hk x
  omega

private theorem ufLink_amortized {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k)
    {rx ry : Fin k} (hrx : s.parent rx = rx) (hry : s.parent ry = ry) :
    (ufLink s rx ry).cost ≤ 8 ∧ ufPotential s ≤ ufPotential (ufLink s rx ry).val := by
  unfold ufLink
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
  by_cases hsame : rx = ry
  · simp only [hsame, decide_true, ↓reduceIte, Comp.pure_val, Comp.pure_cost]
    exact ⟨by omega, le_refl _⟩
  · simp only [hsame, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
      Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    by_cases hlt1 : s.rank rx < s.rank ry
    · simp only [hlt1, decide_true, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
      exact ⟨by omega, ufPotential_linkRoots_ge hs hk hry hrx (Ne.symm hsame) false⟩
    · simp only [hlt1, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
        Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
      by_cases hlt2 : s.rank ry < s.rank rx
      · simp only [hlt2, decide_true, ↓reduceIte, Comp.emit_val, Comp.emit_cost]
        exact ⟨by omega, ufPotential_linkRoots_ge hs hk hrx hry hsame false⟩
      · simp only [hlt2, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val',
          Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        exact ⟨by omega, ufPotential_linkRoots_ge hs hk hrx hry hsame true⟩

/-- Amortized cost bound for a single `ufUnion`. -/
theorem ufUnion_amortized {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k) (x y : Fin k) :
    (ufUnion s x y).cost + 3 * ufPotential s ≤ 30 + 3 * ufPotential (ufUnion s x y).val := by
  obtain ⟨hr1, _, _, hroot1, hinv1, _, _⟩ := ufFind_spec hs x
  set s1 := (ufFind s x).val.2
  set rx := (ufFind s x).val.1
  obtain ⟨hr2, _, _, hroot2, hinv2, _, _⟩ := ufFind_spec hinv1 y
  set s2 := (ufFind s1 y).val.2
  set ry := (ufFind s1 y).val.1
  have hrx_root : s2.parent rx = rx := by
    have : rootOf s2 x = rx := by rw [hroot2 x, hroot1 x, hr1]
    rw [← this]; exact rootOf_isRoot hinv2 x
  have hry_root : s2.parent ry = ry := by
    have : rootOf s2 y = ry := by rw [hroot2 y, hr2]
    rw [← this]; exact rootOf_isRoot hinv2 y
  have hf1 := ufFind_amortized hs hk x
  have hf2 := ufFind_amortized hinv1 hk y
  have ⟨hl_cost, hl_pot⟩ := ufLink_amortized hinv2 hk hrx_root hry_root
  unfold ufUnion
  simp only [Comp.bind_val', Comp.bind_cost']
  change (ufFind s x).cost + ((ufFind s1 y).cost + (ufLink s2 rx ry).cost) + 3 * ufPotential s ≤
    30 + 3 * ufPotential (ufLink s2 rx ry).val
  have h1 : (ufFind s x).cost + 3 * ufPotential s ≤ 11 + 3 * ufPotential s1 := hf1
  have h2 : (ufFind s1 y).cost + 3 * ufPotential s1 ≤ 11 + 3 * ufPotential s2 := hf2
  omega

private theorem ufStep_amortized {k : ℕ} {s : UFState k} (hs : UFInv s) (hk : 1 ≤ k)
    (op : UFOp k) :
    UFInv (ufStep s op).val.2 ∧
    (ufStep s op).cost + 3 * ufPotential s ≤ 30 + 3 * ufPotential (ufStep s op).val.2 := by
  cases op with
  | find x =>
    have hinv := (ufFind_spec hs x).2.2.2.2.1
    have ham := ufFind_amortized hs hk x
    unfold ufStep
    simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost]
    exact ⟨hinv, by omega⟩
  | union x y =>
    have hinv := (ufUnion_spec hs x y).1
    have ham := ufUnion_amortized hs hk x y
    unfold ufStep
    simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost]
    exact ⟨hinv, by omega⟩

private theorem ufRunFrom_amortized {k : ℕ} (s : UFState k) (hs : UFInv s) (hk : 1 ≤ k)
    (ops : List (UFOp k)) :
    UFInv (ufRunFrom s ops).val.1 ∧
    (ufRunFrom s ops).cost + 3 * ufPotential s ≤
      30 * ops.length + 3 * ufPotential (ufRunFrom s ops).val.1 := by
  induction ops generalizing s with
  | nil =>
    simp [ufRunFrom, hs]
  | cons op rest ih =>
    unfold ufRunFrom
    simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, List.length_cons]
    obtain ⟨hinv1, ham1⟩ := ufStep_amortized hs hk op
    obtain ⟨hinv2, ham2⟩ := ih (ufStep s op).val.2 hinv1
    exact ⟨hinv2, by omega⟩

/-- Exact natural-number cost bound for `ufRunOps`. -/
theorem ufRunOps_cost_nat_le (k : ℕ) (hk : 1 ≤ k) (ops : List (UFOp k)) :
    (ufRunOps k ops).cost ≤ 30 * ops.length + 3 * k * ufB1 k + 8 * k := by
  unfold ufRunOps
  simp only [Comp.bind_cost']
  obtain ⟨hinv_f, ham⟩ := ufRunFrom_amortized (ufInit k).val (ufInit_inv k) hk ops
  have hpot0 := ufPotential_init k
  have hpotf := ufPotential_le hinv_f hk
  have hinit : (ufInit k).cost = 2 * k := by simp [ufInit]
  have hassoc : 3 * (k * ufB1 k) = 3 * k * ufB1 k := by ring
  omega

/-- **Lemma 3.6 (`lem:unions`)**: On `k ≥ 1` items, initialization and `Q` union or
find operations take at most `34 * (Q + k * τ(k))` elementary operations in total. -/
theorem ufRunOps_cost_le (k : ℕ) (hk : 1 ≤ k) (ops : List (UFOp k)) :
    ((ufRunOps k ops).cost : ℝ) ≤ 34 * ((ops.length : ℝ) + (k : ℝ) * tau k) := by
  have hnat : ((ufRunOps k ops).cost : ℝ) ≤
      30 * (ops.length : ℝ) + 3 * (k : ℝ) * (ufB1 k : ℝ) + 8 * (k : ℝ) := by
    exact_mod_cast ufRunOps_cost_nat_le k hk ops
  have hb1 : (ufB1 k : ℝ) ≤ 10 * tau k := ufB1_le_ten_tau k
  have htau2 : (2 : ℝ) ≤ tau k := tau_ge_two k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hq0 : (0 : ℝ) ≤ (ops.length : ℝ) := Nat.cast_nonneg ops.length
  nlinarith

/-- Linking two roots leaves every other component's representative unchanged. -/
theorem ufLink_rootOf_of_ne {k : ℕ} {s : UFState k} (hs : UFInv s)
    {rx ry u : Fin k} (hrx : s.parent rx = rx) (hry : s.parent ry = ry)
    (hux : rootOf s u ≠ rx) (huy : rootOf s u ≠ ry) :
    rootOf (ufLink s rx ry).val u = rootOf s u := by
  unfold ufLink
  simp only [Comp.bind_val',Comp.emit_val]
  by_cases hsame : rx = ry
  · simp only [hsame,decide_true,ite_true,Comp.pure_val]
  · simp only [hsame,decide_false,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val]
    by_cases hlt1 : s.rank rx < s.rank ry
    · simp only [hlt1,decide_true,ite_true,Comp.emit_val]
      have h := (linkRoots_spec hs hry hrx (Ne.symm hsame) false (by simpa using hlt1)).1 u
      simpa [hux,linkRoots] using h
    · simp only [hlt1,decide_false,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val]
      by_cases hlt2 : s.rank ry < s.rank rx
      · simp only [hlt2,decide_true,ite_true,Comp.emit_val]
        have h := (linkRoots_spec hs hrx hry hsame false (by simpa using hlt2)).1 u
        simpa [huy,linkRoots] using h
      · simp only [hlt2,decide_false,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val]
        have hrank : s.rank ry = s.rank rx := by omega
        have h := (linkRoots_spec hs hrx hry hsame true (by simpa using hrank)).1 u
        simpa [huy,linkRoots] using h

/-- A union preserves the representative of every component disjoint from
both components being merged, including through both path compressions. -/
theorem ufUnion_rootOf_of_ne {k : ℕ} {s : UFState k} (hs : UFInv s)
    (x y u : Fin k) (hux : rootOf s u ≠ rootOf s x) (huy : rootOf s u ≠ rootOf s y) :
    rootOf (ufUnion s x y).val u = rootOf s u := by
  obtain ⟨hr1,_,_,hroot1,hinv1,_,_⟩ := ufFind_spec hs x
  set s1 := (ufFind s x).val.2
  set rx := (ufFind s x).val.1
  obtain ⟨hr2,_,_,hroot2,hinv2,_,_⟩ := ufFind_spec hinv1 y
  set s2 := (ufFind s1 y).val.2
  set ry := (ufFind s1 y).val.1
  have hroot : ∀ v, rootOf s2 v = rootOf s v := fun v => (hroot2 v).trans (hroot1 v)
  have hrx : s2.parent rx = rx := by
    have h : rootOf s2 x = rx := by rw [hroot x,hr1]
    rw [← h]
    exact rootOf_isRoot hinv2 x
  have hry : s2.parent ry = ry := by
    have h : rootOf s2 y = ry := by rw [hroot2 y,hr2]
    rw [← h]
    exact rootOf_isRoot hinv2 y
  have hne1 : rootOf s2 u ≠ rx := by
    rw [hroot u,hr1]
    exact hux
  have hne2 : rootOf s2 u ≠ ry := by
    rw [hroot u,hr2,hroot1 y]
    exact huy
  change rootOf (ufLink s2 rx ry).val u = rootOf s u
  exact (ufLink_rootOf_of_ne hinv2 hrx hry hne1 hne2).trans (hroot u)

theorem ufLink_rootOf_mem {k : ℕ} {s : UFState k} (hs : UFInv s)
    {rx ry u : Fin k} (hrx : s.parent rx = rx) (hry : s.parent ry = ry)
    (hu : rootOf s u = rx ∨ rootOf s u = ry) :
    rootOf (ufLink s rx ry).val u = rx ∨ rootOf (ufLink s rx ry).val u = ry := by
  unfold ufLink
  simp only [Comp.bind_val',Comp.emit_val]
  by_cases hsame : rx = ry
  · simpa only [hsame,decide_true,ite_true,Comp.pure_val] using hu
  · simp only [hsame,decide_false,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val]
    by_cases hlt1 : s.rank rx < s.rank ry
    · simp only [hlt1,decide_true,ite_true,Comp.emit_val]
      have hh := (linkRoots_spec hs hry hrx (Ne.symm hsame) false (by simpa using hlt1)).1 u
      have h : rootOf (linkRoots s ry rx false) u = rx ∨
          rootOf (linkRoots s ry rx false) u = ry := by
        rw [hh]
        split_ifs
        · exact Or.inr rfl
        · exact hu
      simpa [linkRoots] using h
    · simp only [hlt1,decide_false,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val]
      by_cases hlt2 : s.rank ry < s.rank rx
      · simp only [hlt2,decide_true,ite_true,Comp.emit_val]
        have hh := (linkRoots_spec hs hrx hry hsame false (by simpa using hlt2)).1 u
        have h : rootOf (linkRoots s rx ry false) u = rx ∨
            rootOf (linkRoots s rx ry false) u = ry := by
          rw [hh]
          split_ifs
          · exact Or.inl rfl
          · exact hu
        simpa [linkRoots] using h
      · simp only [hlt2,decide_false,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.emit_val]
        have hrank : s.rank ry = s.rank rx := by omega
        have hh := (linkRoots_spec hs hrx hry hsame true (by simpa using hrank)).1 u
        have h : rootOf (linkRoots s rx ry true) u = rx ∨
            rootOf (linkRoots s rx ry true) u = ry := by
          rw [hh]
          split_ifs
          · exact Or.inl rfl
          · exact hu
        simpa [linkRoots] using h

/-- The representative of the merged component is one of its two original
representatives; no new representative identifier is introduced. -/
theorem ufUnion_rootOf_mem {k : ℕ} {s : UFState k} (hs : UFInv s) (x y : Fin k) :
    rootOf (ufUnion s x y).val x = rootOf s x ∨
      rootOf (ufUnion s x y).val x = rootOf s y := by
  obtain ⟨hr1,_,_,hroot1,hinv1,_,_⟩ := ufFind_spec hs x
  set s1 := (ufFind s x).val.2
  set rx := (ufFind s x).val.1
  obtain ⟨hr2,_,_,hroot2,hinv2,_,_⟩ := ufFind_spec hinv1 y
  set s2 := (ufFind s1 y).val.2
  set ry := (ufFind s1 y).val.1
  have hroot : ∀ v, rootOf s2 v = rootOf s v := fun v => (hroot2 v).trans (hroot1 v)
  have hxr : rootOf s2 x = rx := by rw [hroot x,hr1]
  have hyr : rootOf s2 y = ry := by rw [hroot2 y,hr2]
  have hrx : s2.parent rx = rx := by
    rw [← hxr]
    exact rootOf_isRoot hinv2 x
  have hry : s2.parent ry = ry := by
    rw [← hyr]
    exact rootOf_isRoot hinv2 y
  have h := ufLink_rootOf_mem hinv2 hrx hry (Or.inl hxr)
  change rootOf (ufLink s2 rx ry).val x = rootOf s x ∨
    rootOf (ufLink s2 rx ry).val x = rootOf s y
  simpa only [hr1,hr2,hroot1 y] using h

/-- Appending a union joins exactly the two old equivalence classes. -/
theorem ufEquiv_append_union {k : ℕ} (ops : List (UFOp k)) (x y u v : Fin k) :
    ufEquiv (ops ++ [.union x y]) u v ↔
      ufEquiv ops u v ∨
      (ufEquiv ops u x ∧ ufEquiv ops v y) ∨
      (ufEquiv ops u y ∧ ufEquiv ops v x) := by
  have hEquiv : Equivalence (ufEquiv ops) :=
    ⟨fun a => Relation.EqvGen.refl a,
      fun h => Relation.EqvGen.symm _ _ h,
      fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩
  have hbase : ufEquiv (ops ++ [.union x y]) u v ↔
      Relation.EqvGen (fun a b => ufEquiv ops a b ∨ (a = x ∧ b = y)) u v := by
    constructor
    · intro h
      apply eqvGen_mono' (fun a b hm => ?_) h
      rcases List.mem_append.mp hm with hold | hnew
      · exact Or.inl (Relation.EqvGen.rel _ _ hold)
      · have he : UFOp.union a b = UFOp.union x y := List.mem_singleton.mp hnew
        cases he
        exact Or.inr ⟨rfl,rfl⟩
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with hold | ⟨rfl,rfl⟩
        · exact eqvGen_mono' (fun p q hp => List.mem_append_left _ hp) hold
        · exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (List.mem_singleton_self _))
      | refl a => exact Relation.EqvGen.refl a
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact hbase.trans (eqvGen_add_edge (ufEquiv ops) x y hEquiv u v)

end SSSP.Primitives
