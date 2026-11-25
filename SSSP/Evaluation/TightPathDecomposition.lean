import SSSP.Evaluation.Hierarchy
import Mathlib.Tactic

set_option autoImplicit false

namespace SSSP.Evaluation.StateGraph.Walk

open SSSP.Model

/-- Every state visited by the walk, including its two endpoints, satisfies `P`. -/
def StaysIn {phys : Multigraph} {D : StateGraph phys} (P : Fin D.N → Prop) :
    ∀ {x y : Fin D.N}, D.Walk x y → Prop
  | _, _, .nil x => P x
  | x, _, .cons _ _ _ rest => P x ∧ StaysIn P rest

/-- A walk ending in `P` either stays in `P`, or has a last entrance into `P`.
The suffix after that entrance stays in `P`; the length identity retains the
entire prefix, crossing arc, and suffix without dropping any edge weights. -/
theorem staysIn_or_lastEntrance {phys : Multigraph} {D : StateGraph phys}
    (P : Fin D.N → Prop) [DecidablePred P] {x y : Fin D.N}
    (p : D.Walk x y) (hy : P y) :
    StaysIn P p ∨
      ∃ (a b : Fin D.N) (pre : D.Walk x a) (e : Fin D.M)
        (he_src : D.src e = a) (he_dst : D.dst e = b) (post : D.Walk b y),
        ¬ P a ∧ StaysIn P post ∧
        p.len = pre.len + D.len e + post.len := by
  induction p with
  | nil x => exact Or.inl hy
  | @cons x z y e hs hd rest ih =>
    rcases ih hy with hstay | ⟨a, b, pre, f, hfs, hfd, post, hna, hp, hlen⟩
    · by_cases hx : P x
      · exact Or.inl ⟨hx, hstay⟩
      · refine Or.inr ⟨x, z, .nil x, e, hs, hd, rest, hx, hstay, ?_⟩
        simp only [len, zero_add]
    · refine Or.inr ⟨a, b, .cons e hs hd pre, f, hfs, hfd, post, hna, hp, ?_⟩
      simp only [len]
      rw [hlen]
      ring

/-- The first state of a walk staying in `P` belongs to `P`. -/
theorem staysIn_start {phys : Multigraph} {D : StateGraph phys}
    {P : Fin D.N → Prop} {x y : Fin D.N} (p : D.Walk x y)
    (h : StaysIn P p) : P x := by
  cases p with
  | nil => exact h
  | cons => exact h.1

/-- The last state of a walk staying in `P` belongs to `P`. -/
theorem staysIn_end {phys : Multigraph} {D : StateGraph phys}
    {P : Fin D.N → Prop} {x y : Fin D.N} (p : D.Walk x y)
    (h : StaysIn P p) : P y := by
  induction p with
  | nil => exact h
  | cons _ _ _ _ ih => exact ih h.2

/-- Last entrance retains membership in any ambient region containing the
original walk, including the crossing source and destination. -/
theorem staysIn_or_lastEntrance_ambient {phys : Multigraph} {D : StateGraph phys}
    (P Q : Fin D.N → Prop) [DecidablePred P] {x y : Fin D.N}
    (p : D.Walk x y) (hy : P y) (hq : StaysIn Q p) :
    StaysIn P p ∨
      ∃ (a b : Fin D.N) (pre : D.Walk x a) (e : Fin D.M)
        (he_src : D.src e = a) (he_dst : D.dst e = b) (post : D.Walk b y),
        ¬ P a ∧ StaysIn P post ∧ StaysIn Q pre ∧ StaysIn Q post ∧
        Q a ∧ Q b ∧ p.len = pre.len + D.len e + post.len := by
  induction p with
  | nil x => exact Or.inl hy
  | @cons x z y e hs hd rest ih =>
    rcases ih hy hq.2 with hstay |
      ⟨a, b, pre, f, hfs, hfd, post, hna, hp, hpreQ, hpostQ, haQ, hbQ, hlen⟩
    · by_cases hx : P x
      · exact Or.inl ⟨hx, hstay⟩
      · refine Or.inr ⟨x, z, .nil x, e, hs, hd, rest, hx, hstay,
          hq.1, hq.2, hq.1, staysIn_start rest hq.2, ?_⟩
        simp only [len, zero_add]
    · refine Or.inr ⟨a, b, .cons e hs hd pre, f, hfs, hfd, post,
        hna, hp, ⟨hq.1, hpreQ⟩, hpostQ, haQ, hbQ, ?_⟩
      simp only [len]
      rw [hlen]
      ring

end SSSP.Evaluation.StateGraph.Walk

namespace SSSP.Evaluation.SeededOrderedHierarchy
open SSSP.Model

/-- Any prefix in an equal-length decomposition of a tight witness is protected.
This applies to the last-entrance decomposition even when only its length
identity, rather than an equality between dependent walk terms, is retained. -/
theorem protected_of_witness_split {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {y a : Fin D.N} (w : H.TightWitness y)
    (pre : D.Walk w.start a) (post : D.Walk a y)
    (hlen : w.walk.len = pre.len + post.len) : H.Protected a := by
  refine ⟨{
    start := w.start
    walk := pre
    startVal := w.startVal
    init_eq := w.init_eq
    tight := ?_ }⟩
  apply H.prefix_tight w.init_eq pre post
  rw [StateGraph.Walk.len_append, ← hlen]
  exact w.tight

end SSSP.Evaluation.SeededOrderedHierarchy
