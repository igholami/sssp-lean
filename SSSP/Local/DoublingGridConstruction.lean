import SSSP.Local.GridDefinitions
import SSSP.Routing.SamplePrimitives

/-! Actual interval merging and doubling. Fuel is an integer supplied by the
calling construction; it is never extracted from a real register. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def mergeIntervalsTraced : List (ℝ × ℝ) → Comp (List (ℝ × ℝ))
  | [] => Comp.pure []
  | [p] => Comp.emit .arrayWrite [p]
  | p :: q :: rest =>
      Comp.bind (Comp.emit .arrayRead p) fun left =>
      Comp.bind (Comp.emit .arrayRead q) fun right =>
      Comp.bind (Comp.realAdd left.2 left.2) fun twice =>
      Comp.bind (Comp.realLe right.1 twice) fun overlap =>
      Comp.bind (Comp.emit .branch overlap) fun join =>
        if join then
          Comp.bind (Comp.realMax left.2 right.2) fun upper =>
            mergeIntervalsTraced ((left.1,upper) :: rest)
        else
          Comp.bind (mergeIntervalsTraced (right :: rest)) fun tail =>
            Comp.emit .arrayWrite (left :: tail)
termination_by xs => xs.length

theorem mergeIntervalsTraced_val (xs : List (ℝ × ℝ)) :
    (mergeIntervalsTraced xs).val = mergeIntervalsAux xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
      cases xs with
      | nil => simp [mergeIntervalsTraced, mergeIntervalsAux, Comp.pure_val]
      | cons p tail =>
          cases tail with
          | nil => simp [mergeIntervalsTraced, mergeIntervalsAux, Comp.emit_val]
          | cons q rest =>
              simp only [mergeIntervalsTraced, Comp.bind_val', Comp.emit_val,
                Comp.realAdd_val, Comp.realMax_val, Comp.realLe, mergeIntervalsAux]
              by_cases ho : q.1 ≤ 2 * p.2
              · have hd : q.1 ≤ p.2 + p.2 := by linarith
                simp only [hd, decide_true, ↓reduceIte, ho, Comp.bind_val', Comp.realMax_val]
                exact ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  ((p.1,max p.2 q.2)::rest) (by simp)
              · have hd : ¬ q.1 ≤ p.2 + p.2 := by linarith
                simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, ho,
                  Comp.bind_val', Comp.emit_val]
                congr 1
                exact ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  (q::rest) (by simp)

theorem mergeIntervalsTraced_cost (xs : List (ℝ × ℝ)) :
    (mergeIntervalsTraced xs).cost ≤ 8 * xs.length := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
      cases xs with
      | nil => simp [mergeIntervalsTraced, Comp.pure_cost]
      | cons p tail =>
          cases tail with
          | nil => simp only [mergeIntervalsTraced, Comp.emit_cost]; simp only [List.length_singleton] at hn; omega
          | cons q rest =>
              simp only [mergeIntervalsTraced, Comp.bind_cost', Comp.bind_val',
                Comp.emit_cost, Comp.emit_val, Comp.realAdd_val, Comp.realAdd_cost,
                Comp.realLe_cost]
              cases ho : (Comp.realLe q.1 (p.2 + p.2)).val with
              | false =>
                  simp only [ho, Bool.false_eq_true, ↓reduceIte, Comp.bind_cost',
                    Comp.emit_cost]
                  have hr := ih (q::rest).length (by simp only [List.length_cons] at hn ⊢; omega) (q::rest) rfl
                  simp only [List.length_cons] at hr hn ⊢
                  omega
              | true =>
                  simp only [ho, ↓reduceIte, Comp.bind_cost', Comp.realMax_cost,
                    Comp.realMax_val]
                  have hr := ih ((p.1,max p.2 q.2)::rest).length
                    (by simp only [List.length_cons] at hn ⊢; omega)
                    ((p.1,max p.2 q.2)::rest) rfl
                  simp only [List.length_cons] at hr hn ⊢
                  omega

/-- Produce the powers by additions. The branch reads the actual compared
registers. When fuel is exhausted the function returns without examining reals. -/
noncomputable def doublingPoints : ℕ → ℝ → ℝ → Comp (List ℝ)
  | 0, _, _ => Comp.pure []
  | fuel+1, lower, upper =>
      Comp.bind (Comp.realLt upper lower) fun finished =>
      Comp.bind (Comp.emit .branch finished) fun done =>
        if done then Comp.pure [] else
          Comp.bind (Comp.realAdd lower lower) fun next =>
          Comp.bind (doublingPoints fuel next upper) fun tail =>
            Comp.emit .arrayWrite (lower :: tail)

theorem doublingPoints_cost (fuel : ℕ) (lower upper : ℝ) :
    (doublingPoints fuel lower upper).cost ≤
      4 * (doublingPoints fuel lower upper).val.length + 2 := by
  induction fuel generalizing lower with
  | zero => simp [doublingPoints, Comp.pure_cost, Comp.pure_val]
  | succ fuel ih =>
      simp only [doublingPoints, Comp.bind_cost', Comp.bind_val', Comp.emit_val,
        Comp.emit_cost, Comp.realLt_cost]
      cases h : (Comp.realLt upper lower).val <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, Comp.pure_cost, Comp.pure_val,
          Comp.bind_cost', Comp.bind_val', Comp.realAdd_cost, Comp.realAdd_val,
          Comp.emit_cost, Comp.emit_val, List.length_cons, List.length_nil]
      · have hr := ih (lower+lower)
        omega
      · omega

theorem doublingPoints_length (fuel : ℕ) (lower upper : ℝ) :
    (doublingPoints fuel lower upper).val.length ≤ fuel := by
  induction fuel generalizing lower with
  | zero => simp [doublingPoints, Comp.pure_val]
  | succ fuel ih =>
      simp only [doublingPoints, Comp.bind_val', Comp.emit_val]
      cases h : (Comp.realLt upper lower).val <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, Comp.pure_val,
          Comp.bind_val', Comp.realAdd_val, Comp.emit_val, List.length_cons, List.length_nil]
      · have hr := ih (lower+lower)
        omega
      · omega

theorem doublingPoints_bounds (fuel : ℕ) (lower upper : ℝ) (hl : 0 < lower) :
    ∀ x ∈ (doublingPoints fuel lower upper).val, 0 < x ∧ lower ≤ x ∧ x ≤ upper := by
  induction fuel generalizing lower with
  | zero => simp [doublingPoints, Comp.pure_val]
  | succ fuel ih =>
      simp only [doublingPoints, Comp.bind_val', Comp.emit_val, Comp.realLt]
      by_cases hd : upper < lower
      · simp [hd, Comp.pure_val]
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte,
          Comp.bind_val', Comp.realAdd_val, Comp.emit_val]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hl, le_rfl, le_of_not_gt hd⟩
        · obtain ⟨hp,hlo,hhi⟩ := ih (lower+lower) (by linarith) x hx
          exact ⟨hp, by linarith, hhi⟩

theorem doublingPoints_pairwise (fuel : ℕ) (lower upper : ℝ) (hl : 0 < lower) :
    (doublingPoints fuel lower upper).val.Pairwise (fun a b => 2*a ≤ b) := by
  induction fuel generalizing lower with
  | zero => simp [doublingPoints, Comp.pure_val]
  | succ fuel ih =>
      simp only [doublingPoints, Comp.bind_val', Comp.emit_val, Comp.realLt]
      by_cases hd : upper < lower
      · simp [hd, Comp.pure_val]
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte,
          Comp.bind_val', Comp.realAdd_val, Comp.emit_val]
        apply List.pairwise_cons.mpr
        refine ⟨?_, ih (lower+lower) (by linarith)⟩
        intro x hx
        have hb := (doublingPoints_bounds fuel (lower+lower) upper (by linarith) x hx).2.1
        linarith

/-- Fuel sufficiency is a proof-only inequality. Coverage uses only the points
actually returned by the repeated-addition computation. -/
theorem doublingPoints_covers (fuel : ℕ) (lower upper : ℝ) (hl : 0 < lower)
    (hf : upper < lower * (2:ℝ)^fuel) (x : ℝ) (hx : lower ≤ x) (hu : x ≤ upper) :
    ∃ p ∈ (doublingPoints fuel lower upper).val, p ≤ x ∧ x < 2*p := by
  induction fuel generalizing lower with
  | zero => simp only [pow_zero, mul_one] at hf; linarith
  | succ fuel ih =>
      have hn : ¬ upper < lower := by linarith
      simp only [doublingPoints, Comp.bind_val', Comp.emit_val, Comp.realLt, hn,
        decide_false, Bool.false_eq_true, ↓reduceIte, Comp.realAdd_val]
      by_cases hnext : x < 2*lower
      · exact ⟨lower, List.mem_cons_self, hx, hnext⟩
      · have hf' : upper < (lower+lower)*(2:ℝ)^fuel := by
          rw [pow_succ] at hf
          nlinarith
        obtain ⟨p,hp,hpx,hxp⟩ := ih (lower+lower) (by linarith) hf' (by linarith)
        exact ⟨p,List.mem_cons_of_mem _ hp,hpx,hxp⟩


noncomputable def appendGridPoints : List ℝ → List ℝ → Comp (List ℝ)
  | [], tail => Comp.pure tail
  | x::xs, tail => Comp.bind (appendGridPoints xs tail) fun rest =>
      Comp.emit .arrayWrite (x::rest)

@[simp] theorem appendGridPoints_val (xs tail : List ℝ) :
    (appendGridPoints xs tail).val = xs ++ tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendGridPoints, Comp.bind_val', Comp.emit_val, ih]

@[simp] theorem appendGridPoints_cost (xs tail : List ℝ) :
    (appendGridPoints xs tail).cost = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendGridPoints, Comp.bind_cost', Comp.emit_cost, ih]

noncomputable def buildComponentGridPoints (fuel : ℕ) : List (ℝ × ℝ) → Comp (List ℝ)
  | [] => Comp.pure []
  | c::cs =>
      Comp.bind (doublingPoints fuel c.1 c.2) fun head =>
      Comp.bind (buildComponentGridPoints fuel cs) fun tail =>
        appendGridPoints head tail

theorem buildComponentGridPoints_val (fuel : ℕ) (cs : List (ℝ × ℝ)) :
    (buildComponentGridPoints fuel cs).val =
      cs.flatMap (fun c => (doublingPoints fuel c.1 c.2).val) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [buildComponentGridPoints, Comp.bind_val', ih]

theorem buildComponentGridPoints_cost (fuel : ℕ) (cs : List (ℝ × ℝ)) :
    (buildComponentGridPoints fuel cs).cost ≤
      5 * (buildComponentGridPoints fuel cs).val.length + 2 * cs.length := by
  induction cs with
  | nil => simp [buildComponentGridPoints, Comp.pure_cost, Comp.pure_val]
  | cons c cs ih =>
      have hc := doublingPoints_cost fuel c.1 c.2
      simp only [buildComponentGridPoints, Comp.bind_cost', Comp.bind_val',
        appendGridPoints_cost, appendGridPoints_val, List.length_append, List.length_cons]
      omega

theorem componentGridPoints_pos (fuel : ℕ) (cs : List (ℝ × ℝ))
    (hp : ∀ c ∈ cs, 0 < c.1) :
    ∀ x ∈ (buildComponentGridPoints fuel cs).val, 0 < x := by
  rw [buildComponentGridPoints_val]
  intro x hx
  obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
  exact (doublingPoints_bounds fuel c.1 c.2 (hp c hc) x hx).1

theorem componentGridPoints_pairwise (fuel : ℕ) (cs : List (ℝ × ℝ))
    (hp : ∀ c ∈ cs, 0 < c.1)
    (hs : cs.Pairwise (fun c d => 2*c.2 < d.1)) :
    (buildComponentGridPoints fuel cs).val.Pairwise (fun a b => 2*a ≤ b) := by
  rw [buildComponentGridPoints_val]
  induction cs with
  | nil => simp
  | cons c cs ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
      refine ⟨doublingPoints_pairwise fuel c.1 c.2 (hp c List.mem_cons_self),
        ih (fun d hd => hp d (List.mem_cons_of_mem _ hd)) htail, ?_⟩
      intro a ha b hb
      have hau := (doublingPoints_bounds fuel c.1 c.2 (hp c List.mem_cons_self) a ha).2.2
      obtain ⟨d,hd,hb⟩ := List.mem_flatMap.mp hb
      have hbl := (doublingPoints_bounds fuel d.1 d.2 (hp d (List.mem_cons_of_mem _ hd)) b hb).2.1
      have hsep := hhead d hd
      linarith

/-- Sorting, merging, and generating all grid registers are actual traced
computations. Fuel is independent combinatorial input, certified to cover the
merged intervals. The returned grid indexes exactly the generated point list. -/
noncomputable def buildMergedDoublingGridTraced (fuel : ℕ) (intervals : List (ℝ × ℝ))
    (hpos : ∀ p ∈ intervals, 0 < p.1 ∧ p.1 ≤ p.2)
    (hf : ∀ c ∈ mergeIntervalsAux (SSSP.Routing.mergeSortComp Prod.fst intervals).val,
      c.2 < c.1 * (2:ℝ)^fuel) :
    Comp {grid : DoublingGrid // ∀ p ∈ intervals, ∀ x : ℝ, p.1 ≤ x → x ≤ p.2 →
      ∃ i : Fin grid.len, grid.base i ≤ x ∧ x < 2*grid.base i} := by
  let sortRun := SSSP.Routing.mergeSortComp Prod.fst intervals
  let mergeRun := mergeIntervalsTraced sortRun.val
  let pointsRun := buildComponentGridPoints fuel mergeRun.val
  have hsort := SSSP.Routing.mergeSortComp_sorted Prod.fst intervals
  have hperm := SSSP.Routing.mergeSortComp_perm Prod.fst intervals
  have hpos' : ∀ p ∈ sortRun.val, 0 < p.1 ∧ p.1 ≤ p.2 :=
    fun p hp => hpos p (hperm.mem_iff.mp hp)
  have hm := mergeIntervalsAux_spec sortRun.val hpos' hsort
  have hmerge : mergeRun.val = mergeIntervalsAux sortRun.val := mergeIntervalsTraced_val _
  have hpointPos : ∀ x ∈ pointsRun.val, 0 < x := by
    apply componentGridPoints_pos
    intro c hc
    exact (hm.1 c (hmerge ▸ hc)).1
  have hpointOrder : pointsRun.val.Pairwise (fun a b => 2*a ≤ b) := by
    apply componentGridPoints_pairwise
    · intro c hc
      exact (hm.1 c (hmerge ▸ hc)).1
    · rw [hmerge]
      exact hm.2.1
  let grid : DoublingGrid :=
    { len := pointsRun.val.length
      base := fun i => pointsRun.val[i.val]
      base_pos := fun i => hpointPos _ (List.getElem_mem i.isLt)
      disjoint_step := fun i hi => List.pairwise_iff_getElem.mp hpointOrder
        i.val (i.val+1) i.isLt hi (by omega) }
  have hcover : ∀ p ∈ intervals, ∀ x : ℝ, p.1 ≤ x → x ≤ p.2 →
      ∃ i : Fin grid.len, grid.base i ≤ x ∧ x < 2*grid.base i := by
    intro p hp x hx hu
    obtain ⟨c,hc,hcl,hcu⟩ := hm.2.2.1 p (hperm.mem_iff.mpr hp)
    have hc' : c ∈ mergeRun.val := hmerge.symm ▸ hc
    obtain ⟨a,ha,hal,hau⟩ := doublingPoints_covers fuel c.1 c.2 (hm.1 c hc).1
      (hf c hc) x (hcl.trans hx) (hu.trans hcu)
    have ham : a ∈ pointsRun.val := by
      rw [buildComponentGridPoints_val]
      exact List.mem_flatMap.mpr ⟨c,hc',ha⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem ham
    exact ⟨⟨i,hi⟩,by simpa only [grid,he] using hal,by simpa only [grid,he] using hau⟩
  exact ⟨⟨grid,hcover⟩,sortRun.trace ++ mergeRun.trace ++ pointsRun.trace⟩

/-- Cost includes comparison sorting, every interval merge, every generated
register and every copied output-list cell. No scan is charged by a bulk emit. -/
theorem buildMergedDoublingGridTraced_cost (fuel : ℕ) (intervals : List (ℝ × ℝ))
    (hpos : ∀ p ∈ intervals, 0 < p.1 ∧ p.1 ≤ p.2)
    (hf : ∀ c ∈ mergeIntervalsAux (SSSP.Routing.mergeSortComp Prod.fst intervals).val,
      c.2 < c.1 * (2:ℝ)^fuel) :
    let sorted := (SSSP.Routing.mergeSortComp Prod.fst intervals).val
    let merged := (mergeIntervalsTraced sorted).val
    let points := (buildComponentGridPoints fuel merged).val
    (buildMergedDoublingGridTraced fuel intervals hpos hf).cost ≤
      3 * Nat.clog 2 (intervals.length+2) * intervals.length +
      8 * intervals.length + 5 * points.length + 2 * merged.length := by
  let sortRun := SSSP.Routing.mergeSortComp Prod.fst intervals
  let mergeRun := mergeIntervalsTraced sortRun.val
  let pointsRun := buildComponentGridPoints fuel mergeRun.val
  have hs := SSSP.Routing.mergeSortComp_cost_le Prod.fst intervals
  have hm := mergeIntervalsTraced_cost sortRun.val
  have hp := buildComponentGridPoints_cost fuel mergeRun.val
  have hlen : sortRun.val.length = intervals.length :=
    (SSSP.Routing.mergeSortComp_perm Prod.fst intervals).length_eq
  change (sortRun.trace ++ mergeRun.trace ++ pointsRun.trace).length ≤ _
  simp only [List.length_append]
  change sortRun.cost + mergeRun.cost + pointsRun.cost ≤
    3 * Nat.clog 2 (intervals.length+2) * intervals.length +
      8 * intervals.length + 5 * pointsRun.val.length + 2 * mergeRun.val.length
  change sortRun.cost ≤ _ at hs
  rw [hlen] at hm
  change mergeRun.cost ≤ 8 * intervals.length at hm
  change pointsRun.cost ≤ 5 * pointsRun.val.length + 2 * mergeRun.val.length at hp
  omega

end SSSP.Local
