import SSSP.Auxiliary.OctaveSpans
import SSSP.Primitives.BinarySearch

/-! Searches use retained grid entries and comparisons. Logarithmic formulas occur
only in the specification of the returned indices. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

/-- Compare a radius with an indexed stored grid value. Indices beyond the
stored grid compare as positive infinity. -/
noncomputable def radiusGridLookup (len : ℕ) (table : Fin len → ℝ)
    (radius : ℝ) (j : ℕ) : Comp Bool :=
  if h : j < len then
    Comp.bind (Comp.emit .wordCmp true) fun _ =>
    Comp.bind (Comp.emit .arrayRead (table ⟨j, h⟩)) fun entry =>
      Comp.emit .realCompare (decide (radius < entry))
  else Comp.emit .wordCmp true

noncomputable def radiusGridTest (len : ℕ) (table : Fin len → ℝ)
    (radius : ℝ) (offset i : ℕ) : Comp Bool :=
  Comp.bind (Comp.emit .wordAdd (i + offset)) (radiusGridLookup len table radius)

theorem radiusGridTest_cost (len : ℕ) (table : Fin len → ℝ)
    (radius : ℝ) (offset i : ℕ) :
    (radiusGridTest len table radius offset i).cost ≤ 4 := by
  simp only [radiusGridTest, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  unfold radiusGridLookup
  split_ifs <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Certificate for a retained piece grid. The array is runtime data; equality
with the mathematical dyadic grid is proof-only. -/
structure RadiusGridTable (v : Fin (auxGraph D cert).n) where
  len : ℕ
  size_eq : len = gridLen D cert (graphPieceRep D cert v)
  entry : Fin len → ℝ
  correct : ∀ i, entry i = gridVal D cert (graphPieceRep D cert v) i.val

theorem radiusGridTest_q (v : Fin (auxGraph D cert).n)
    (hv : v ≠ auxRoot D cert) (table : RadiusGridTable D cert v) (i : ℕ) :
    (radiusGridTest _ table.entry (auxr D cert v) 6 i).val = decide (qIdx D cert v ≤ i) := by
  have hsize := table.size_eq
  have hu := uIdx_lt_gridLen D cert hv
  have hqu := qIdx_add_five_lt_uIdx D cert hv
  have hq := qVal_bounds D cert hv
  have hc := mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  have hmono := (gridVal_strictMono D cert hc).monotone
  have hdouble : ∀ k, gridVal D cert (graphPieceRep D cert v) (k + 1) =
      2 * gridVal D cert (graphPieceRep D cert v) k := by
    intro k; simp only [gridVal, pow_succ]; ring
  have h64 : ∀ k, gridVal D cert (graphPieceRep D cert v) (k + 6) =
      64 * gridVal D cert (graphPieceRep D cert v) k := by
    intro k; simp only [gridVal, pow_add]; norm_num; ring
  simp only [radiusGridTest, Comp.bind_val', Comp.emit_val]
  unfold radiusGridLookup
  split_ifs with h
  · simp only [Comp.bind_val', Comp.emit_val]
    rw [table.correct]
    apply decide_eq_decide.mpr
    constructor
    · intro hlt
      by_contra hn
      have hle := hmono (show i + 1 ≤ qIdx D cert v by omega)
      rw [hdouble] at hle
      rw [h64] at hlt
      have hlow := hq.1
      change 32 * gridVal D cert (graphPieceRep D cert v) (qIdx D cert v) ≤ _ at hlow
      linarith [hlow]
    · intro hle
      have hg := hmono hle
      rw [h64]
      have hb := hq.2
      change _ < 64 * gridVal D cert (graphPieceRep D cert v) (qIdx D cert v) at hb
      linarith
  · have hle : qIdx D cert v ≤ i := by omega
    simp only [hle, decide_true, Comp.emit_val]

theorem radiusGridTest_u (v : Fin (auxGraph D cert).n)
    (hv : v ≠ auxRoot D cert) (table : RadiusGridTable D cert v) (i : ℕ) :
    (radiusGridTest _ table.entry (auxR D cert v) 0 i).val = decide (uIdx D cert v ≤ i) := by
  have hsize := table.size_eq
  have hu := uIdx_lt_gridLen D cert hv
  have hb := uVal_bounds D cert hv
  have hc := mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  have hmono := (gridVal_strictMono D cert hc).monotone
  simp only [radiusGridTest, Comp.bind_val', Comp.emit_val, Nat.add_zero]
  unfold radiusGridLookup
  split_ifs with h
  · simp only [Comp.bind_val', Comp.emit_val]
    rw [table.correct]
    apply decide_eq_decide.mpr
    constructor
    · intro hlt
      by_contra hn
      have hle := hmono (show i ≤ uIdx D cert v - 1 by omega)
      linarith [hb.2.2]
    · intro hle
      have hg := hmono hle
      have hb' := hb.1
      change _ < gridVal D cert (graphPieceRep D cert v) (uIdx D cert v) at hb'
      exact hb'.trans_le hg
  · have hle : uIdx D cert v ≤ i := by omega
    simp only [hle, decide_true, Comp.emit_val]

/-- Classify a vertex from its previously classified overlapping neighbor.
All real inputs and grid entries are retained runtime data. -/
noncomputable def classifyRadius (v : Fin (auxGraph D cert).n)
    (table : RadiusGridTable D cert v) (r R : ℝ) (finger jump : ℕ) : Comp (ℕ × ℕ) :=
  Comp.bind (fingerSearch (radiusGridTest table.len table.entry r 6)
    finger (jump + 2) (table.len - 7)) fun q =>
  Comp.bind (fingerSearch (radiusGridTest table.len table.entry R 0)
    q (jump + 8) (table.len - 1)) fun u =>
    Comp.pure (q, u)

theorem classifyRadius_correct (u v : Fin (auxGraph D cert).n)
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hsame : graphPieceRep D cert u = graphPieceRep D cert v)
    (hoverlap : rangesOverlap D cert u v) (table : RadiusGridTable D cert v)
    (r R : ℝ) (hr : r = auxr D cert v) (hR : R = auxR D cert v)
    (finger jump : ℕ) (hf : finger = qIdx D cert u)
    (hj : jump = Nat.clog 2 (16 * D.h + 2)) :
    (classifyRadius D cert v table r R finger jump).val = (qIdx D cert v, uIdx D cert v) := by
  subst r; subst R; subst finger; subst jump
  have hjump := finger_jump_bounds D cert hu hv hsame hoverlap
  have hqu := qIdx_add_five_lt_uIdx D cert hv
  have hlen := uIdx_lt_gridLen D cert hv
  have hsize := table.size_eq
  have hq := fingerSearch_correct
    (radiusGridTest table.len table.entry (auxr D cert v) 6)
    (qIdx D cert v) (qIdx D cert u) (Nat.clog 2 (16 * D.h + 2) + 2)
    (table.len - 7) (radiusGridTest_q D cert v hv table) hjump.2.1 hjump.1 (by omega)
  simp only [classifyRadius, Comp.bind_val', Comp.pure_val, hq]
  have hup := fingerSearch_correct
    (radiusGridTest table.len table.entry (auxR D cert v) 0)
    (uIdx D cert v) (qIdx D cert v) (Nat.clog 2 (16 * D.h + 2) + 8)
    (table.len - 1) (radiusGridTest_u D cert v hv table) (by omega) hjump.2.2 (by omega)
  rw [hup]

theorem classifyRadius_cost (v : Fin (auxGraph D cert).n)
    (table : RadiusGridTable D cert v) (r R : ℝ) (finger jump : ℕ) :
    (classifyRadius D cert v table r R finger jump).cost ≤
      40 + 23 * (Nat.clog 2 (2 * (jump + 2) + 2) + 1) +
        23 * (Nat.clog 2 (2 * (jump + 8) + 2) + 1) := by
  have hq := fingerSearch_cost (radiusGridTest table.len table.entry r 6)
    4 finger (jump + 2) (table.len - 7) (radiusGridTest_cost _ _ _ _)
  have hu := fingerSearch_cost (radiusGridTest table.len table.entry R 0)
    4 ((fingerSearch (radiusGridTest table.len table.entry r 6)
      finger (jump + 2) (table.len - 7)).val) (jump + 8) (table.len - 1)
    (radiusGridTest_cost _ _ _ _)
  simp only [classifyRadius, Comp.bind_cost', Comp.pure_cost]
  omega

end SSSP.Auxiliary
