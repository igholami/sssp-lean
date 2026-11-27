import SSSP.Local.DoublingGridConstruction

/-! Combinatorial fuel and aggregate grid-size bounds from uniform interval
widths. The provenance counts in this file are proof objects, never read from a
real register by the grid construction. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

abbrev CountedInterval := (ℝ × ℝ) × ℕ

noncomputable def mergeCountedIntervals : List CountedInterval → List CountedInterval
  | [] => []
  | [p] => [p]
  | p::q::rest =>
      if q.1.1 ≤ 2*p.1.2 then
        mergeCountedIntervals (((p.1.1,max p.1.2 q.1.2),p.2+q.2)::rest)
      else p::mergeCountedIntervals (q::rest)
termination_by xs => xs.length

theorem mergeCountedIntervals_map (xs : List CountedInterval) :
    (mergeCountedIntervals xs).map Prod.fst = mergeIntervalsAux (xs.map Prod.fst) := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
      cases xs with
      | nil => simp [mergeCountedIntervals, mergeIntervalsAux]
      | cons p tail =>
          cases tail with
          | nil => simp [mergeCountedIntervals, mergeIntervalsAux]
          | cons q rest =>
              simp only [mergeCountedIntervals, List.map_cons, mergeIntervalsAux]
              by_cases ho : q.1.1 ≤ 2*p.1.2
              · simp only [ho, ↓reduceIte]
                exact ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  (((p.1.1,max p.1.2 q.1.2),p.2+q.2)::rest) (by simp)
              · simp only [ho, ↓reduceIte, List.map_cons]
                congr 1
                exact ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  (q::rest) (by simp)

theorem mergeCountedIntervals_sum (xs : List CountedInterval) :
    ((mergeCountedIntervals xs).map Prod.snd).sum = (xs.map Prod.snd).sum := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
      cases xs with
      | nil => simp [mergeCountedIntervals]
      | cons p tail =>
          cases tail with
          | nil => simp [mergeCountedIntervals]
          | cons q rest =>
              simp only [mergeCountedIntervals]
              by_cases ho : q.1.1 ≤ 2*p.1.2
              · simp only [ho, ↓reduceIte]
                rw [ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  (((p.1.1,max p.1.2 q.1.2),p.2+q.2)::rest) (by simp)]
                simp [Nat.add_assoc]
              · simp only [ho, ↓reduceIte, List.map_cons, List.sum_cons]
                rw [ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  (q::rest) (by simp)]
                simp

def IntervalWidthInvariant (width : ℕ) (p : CountedInterval) : Prop :=
  0 < p.1.1 ∧ p.1.1 ≤ p.1.2 ∧ 1 ≤ p.2 ∧
    2*p.1.2 ≤ p.1.1*(2:ℝ)^((width+1)*p.2)

theorem intervalWidthInvariant_join (width : ℕ) (p q : CountedInterval)
    (hp : IntervalWidthInvariant width p) (hq : IntervalWidthInvariant width q)
    (ho : q.1.1 ≤ 2*p.1.2) :
    IntervalWidthInvariant width ((p.1.1,max p.1.2 q.1.2),p.2+q.2) := by
  have hpc := hp.2.2.1
  have hqc := hq.2.2.1
  refine ⟨hp.1,hp.2.1.trans (le_max_left _ _),by omega,?_⟩
  have hpow : (2:ℝ)^((width+1)*(p.2+q.2)) =
      (2:ℝ)^((width+1)*p.2)*(2:ℝ)^((width+1)*q.2) := by rw [Nat.mul_add,pow_add]
  rw [hpow]
  have hQ : (1:ℝ) ≤ (2:ℝ)^((width+1)*q.2) := one_le_pow₀ (by norm_num)
  have hpQ := mul_le_mul_of_nonneg_right hp.2.2.2
    (show (0:ℝ) ≤ (2:ℝ)^((width+1)*q.2) by positivity)
  have hoQ := mul_le_mul_of_nonneg_right ho
    (show (0:ℝ) ≤ (2:ℝ)^((width+1)*q.2) by positivity)
  have hPnonneg : (0:ℝ) ≤ p.1.1*(2:ℝ)^((width+1)*p.2) :=
    mul_nonneg hp.1.le (by positivity)
  have hpScale := mul_le_mul_of_nonneg_left hQ hPnonneg
  rcases le_total p.1.2 q.1.2 with hm | hm
  · rw [max_eq_right hm]
    nlinarith only [hq.2.2.2,hoQ,hpQ]
  · rw [max_eq_left hm]
    nlinarith only [hp.2.2.2,hpScale]

theorem mergeCountedIntervals_invariant (width : ℕ) (xs : List CountedInterval)
    (hx : ∀ p ∈ xs, IntervalWidthInvariant width p) :
    ∀ p ∈ mergeCountedIntervals xs, IntervalWidthInvariant width p := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
      cases xs with
      | nil => simp [mergeCountedIntervals]
      | cons p tail =>
          cases tail with
          | nil => simpa only [mergeCountedIntervals] using hx
          | cons q rest =>
              simp only [mergeCountedIntervals]
              by_cases ho : q.1.1 ≤ 2*p.1.2
              · simp only [ho, ↓reduceIte]
                apply ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  (((p.1.1,max p.1.2 q.1.2),p.2+q.2)::rest) ?_ (by simp)
                intro r hr
                rcases List.mem_cons.mp hr with rfl | hr
                · exact intervalWidthInvariant_join width p q
                    (hx p List.mem_cons_self) (hx q (List.mem_cons_of_mem _ List.mem_cons_self)) ho
                · exact hx r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
              · simp only [ho, ↓reduceIte]
                intro r hr
                rcases List.mem_cons.mp hr with rfl | hr
                · exact hx _ List.mem_cons_self
                · exact ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                    (q::rest) (fun r hr => hx r (List.mem_cons_of_mem _ hr)) (by simp) r hr

/-- Uniform-width inputs have a fuel bound depending only on their number and
integer width parameter, including all gaps bridged by interval merging. -/
theorem mergedIntervals_uniform_fuel (width : ℕ) (xs : List (ℝ × ℝ))
    (hpos : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2)
    (hw : ∀ p ∈ xs, p.2 ≤ p.1*(2:ℝ)^width) :
    ∀ c ∈ mergeIntervalsAux xs, c.2 < c.1*(2:ℝ)^((width+1)*xs.length) := by
  let counted : List CountedInterval := xs.map (fun p => (p,1))
  have hm : (mergeCountedIntervals counted).map Prod.fst = mergeIntervalsAux xs := by
    simpa [counted,Function.comp_def] using mergeCountedIntervals_map counted
  have hi : ∀ p ∈ counted, IntervalWidthInvariant width p := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    refine ⟨(hpos r hr).1,(hpos r hr).2,le_rfl,?_⟩
    simp only [Nat.mul_one,pow_succ]
    nlinarith [hw r hr]
  have hs : ((mergeCountedIntervals counted).map Prod.snd).sum = xs.length := by
    rw [mergeCountedIntervals_sum]
    simp [counted,List.map_map,Function.comp_def]
  intro c hc
  rw [←hm] at hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  have hp' := mergeCountedIntervals_invariant width counted hi p hp
  have hcount : p.2 ≤ xs.length := by
    rw [←hs]
    exact List.single_le_sum (fun x hx => Nat.zero_le x) p.2
      (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have hpow := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (Nat.mul_le_mul_left (width+1) hcount)
  have hscale := mul_le_mul_of_nonneg_left hpow hp'.1.le
  have hupper : 0 < p.1.2 := hp'.1.trans_le hp'.2.1
  nlinarith [hp'.2.2.2]

theorem doublingPoints_length_of_bound (fuel limit : ℕ) (lower upper : ℝ)
    (hl : 0 < lower) (hu : upper < lower*(2:ℝ)^limit) :
    (doublingPoints fuel lower upper).val.length ≤ limit := by
  induction limit generalizing fuel lower with
  | zero =>
      simp only [pow_zero,mul_one] at hu
      cases fuel with
      | zero => simp [doublingPoints,Comp.pure_val]
      | succ fuel => simp [doublingPoints,Comp.bind_val',Comp.emit_val,Comp.realLt,hu,Comp.pure_val]
  | succ limit ih =>
      cases fuel with
      | zero => simp [doublingPoints,Comp.pure_val]
      | succ fuel =>
          simp only [doublingPoints,Comp.bind_val',Comp.emit_val,Comp.realLt]
          by_cases hd : upper < lower
          · simp [hd,Comp.pure_val]
          · simp only [hd,decide_false,Bool.false_eq_true,↓reduceIte,
              Comp.bind_val',Comp.realAdd_val,Comp.emit_val,List.length_cons]
            have hu' : upper < (lower+lower)*(2:ℝ)^limit := by
              rw [pow_succ] at hu
              nlinarith
            have h := ih fuel (lower+lower) (by linarith) hu'
            omega

theorem componentGridPoints_length_uniform (width fuel : ℕ) (xs : List (ℝ × ℝ))
    (hpos : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2)
    (hw : ∀ p ∈ xs, p.2 ≤ p.1*(2:ℝ)^width) :
    (buildComponentGridPoints fuel (mergeIntervalsAux xs)).val.length ≤ (width+1)*xs.length := by
  let counted : List CountedInterval := xs.map (fun p => (p,1))
  have hm : (mergeCountedIntervals counted).map Prod.fst = mergeIntervalsAux xs := by
    simpa [counted,Function.comp_def] using mergeCountedIntervals_map counted
  have hi : ∀ p ∈ counted, IntervalWidthInvariant width p := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    refine ⟨(hpos r hr).1,(hpos r hr).2,le_rfl,?_⟩
    simp only [Nat.mul_one,pow_succ]
    nlinarith [hw r hr]
  have hs : ((mergeCountedIntervals counted).map Prod.snd).sum = xs.length := by
    rw [mergeCountedIntervals_sum]
    simp [counted,List.map_map,Function.comp_def]
  have htotal : ∀ ys : List CountedInterval,
      (∀ p ∈ ys, IntervalWidthInvariant width p) →
      (buildComponentGridPoints fuel (ys.map Prod.fst)).val.length ≤
        (width+1)*(ys.map Prod.snd).sum := by
    intro ys
    induction ys with
    | nil => simp [buildComponentGridPoints,Comp.pure_val]
    | cons p ps ih =>
        intro hp
        have hthis := hp p List.mem_cons_self
        have hupper : p.1.2 < p.1.1*(2:ℝ)^((width+1)*p.2) := by
          have hu : 0 < p.1.2 := hthis.1.trans_le hthis.2.1
          nlinarith [hthis.2.2.2]
        have hlen := doublingPoints_length_of_bound fuel ((width+1)*p.2) p.1.1 p.1.2 hthis.1 hupper
        have hrest := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons,buildComponentGridPoints,Comp.bind_val',appendGridPoints_val,
          List.length_append,List.sum_cons,Nat.mul_add]
        omega
  rw [←hm]
  have h := htotal (mergeCountedIntervals counted) (mergeCountedIntervals_invariant width counted hi)
  rwa [hs] at h

theorem mergeIntervalsTraced_length (xs : List (ℝ × ℝ)) :
    (mergeIntervalsTraced xs).val.length ≤ xs.length := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
      cases xs with
      | nil => simp [mergeIntervalsTraced,Comp.pure_val]
      | cons p tail =>
          cases tail with
          | nil => simp only [mergeIntervalsTraced,Comp.emit_val,List.length_singleton] at hn ⊢; omega
          | cons q rest =>
              simp only [mergeIntervalsTraced,Comp.bind_val',Comp.emit_val,Comp.realAdd_val,Comp.realLe]
              by_cases ho : q.1 ≤ p.2+p.2
              · simp only [ho,decide_true,↓reduceIte,Comp.bind_val',Comp.realMax_val]
                have h := ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  ((p.1,max p.2 q.2)::rest) (by simp)
                simp only [List.length_cons] at h hn ⊢
                omega
              · simp only [ho,decide_false,Bool.false_eq_true,↓reduceIte,Comp.bind_val',
                  Comp.emit_val,List.length_cons]
                have h := ih (rest.length+1) (by simp only [List.length_cons] at hn; omega)
                  (q::rest) (by simp)
                simp only [List.length_cons] at h hn
                omega

noncomputable def buildUniformWidthGrid (width : ℕ) (xs : List (ℝ × ℝ))
    (hpos : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2)
    (hw : ∀ p ∈ xs, p.2 ≤ p.1*(2:ℝ)^width) :
    Comp {grid : DoublingGrid // ∀ p ∈ xs, ∀ x : ℝ, p.1 ≤ x → x ≤ p.2 →
      ∃ i : Fin grid.len, grid.base i ≤ x ∧ x < 2*grid.base i} :=
  buildMergedDoublingGridTraced ((width+1)*xs.length) xs hpos (by
    let sorted := (SSSP.Routing.mergeSortComp Prod.fst xs).val
    have hperm := SSSP.Routing.mergeSortComp_perm Prod.fst xs
    have hp : ∀ p ∈ sorted, 0 < p.1 ∧ p.1 ≤ p.2 := fun p hp => hpos p (hperm.mem_iff.mp hp)
    have hwidth : ∀ p ∈ sorted, p.2 ≤ p.1*(2:ℝ)^width := fun p hp => hw p (hperm.mem_iff.mp hp)
    have h := mergedIntervals_uniform_fuel width sorted hp hwidth
    rwa [hperm.length_eq] at h)

theorem buildUniformWidthGrid_cost (width : ℕ) (xs : List (ℝ × ℝ))
    (hpos : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2)
    (hw : ∀ p ∈ xs, p.2 ≤ p.1*(2:ℝ)^width) :
    (buildUniformWidthGrid width xs hpos hw).cost ≤
      3*Nat.clog 2 (xs.length+2)*xs.length + (10+5*(width+1))*xs.length := by
  let sorted := (SSSP.Routing.mergeSortComp Prod.fst xs).val
  have hperm := SSSP.Routing.mergeSortComp_perm Prod.fst xs
  have hp : ∀ p ∈ sorted, 0 < p.1 ∧ p.1 ≤ p.2 := fun p hp => hpos p (hperm.mem_iff.mp hp)
  have hwidth : ∀ p ∈ sorted, p.2 ≤ p.1*(2:ℝ)^width := fun p hp => hw p (hperm.mem_iff.mp hp)
  have hpoints := componentGridPoints_length_uniform width ((width+1)*xs.length) sorted hp hwidth
  have hmerged := mergeIntervalsTraced_length sorted
  rw [hperm.length_eq] at hpoints hmerged
  rw [←mergeIntervalsTraced_val] at hpoints
  unfold buildUniformWidthGrid
  have hc := buildMergedDoublingGridTraced_cost ((width+1)*xs.length) xs hpos
    (by
      have h := mergedIntervals_uniform_fuel width sorted hp hwidth
      rwa [hperm.length_eq] at h)
  change _ ≤ 3*Nat.clog 2 (xs.length+2)*xs.length + 8*xs.length +
    5*(buildComponentGridPoints ((width+1)*xs.length) (mergeIntervalsTraced sorted).val).val.length +
    2*(mergeIntervalsTraced sorted).val.length at hc
  nlinarith only [hc,hpoints,hmerged]

end SSSP.Local
