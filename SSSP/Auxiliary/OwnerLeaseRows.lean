import SSSP.Auxiliary.OwnerRunLeases
import SSSP.Auxiliary.OwnerSchedulerHistory
import SSSP.Auxiliary.OwnerRuntimeMetadata
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical

noncomputable def ownerLeaseRowPotential {n : ℕ} (q frontier : ℝ)
    (row : List (EvalPiece n × ℝ)) : ℝ :=
  (row.map (fun entry => ownerCalendarLease q frontier entry.2)).sum

@[simp] theorem ownerLeaseRowPotential_nil {n : ℕ} (q t : ℝ) :
    ownerLeaseRowPotential q t ([] : List (EvalPiece n × ℝ)) = 0 := rfl

@[simp] theorem ownerLeaseRowPotential_cons {n : ℕ} (q t : ℝ) (p : EvalPiece n) (u : ℝ)
    (row : List (EvalPiece n × ℝ)) :
    ownerLeaseRowPotential q t ((p,u)::row) = ownerCalendarLease q t u + ownerLeaseRowPotential q t row := rfl

 theorem ownerLeaseRowPotential_append {n : ℕ} (q t : ℝ) (xs ys : List (EvalPiece n × ℝ)) :
    ownerLeaseRowPotential q t (xs++ys) = ownerLeaseRowPotential q t xs + ownerLeaseRowPotential q t ys := by
  simp [ownerLeaseRowPotential,List.map_append,List.sum_append]

 theorem ownerLeaseRowPotential_reverse {n : ℕ} (q t : ℝ) (xs : List (EvalPiece n × ℝ)) :
    ownerLeaseRowPotential q t xs.reverse = ownerLeaseRowPotential q t xs := by
  simp [ownerLeaseRowPotential,List.map_reverse,List.sum_reverse]

 theorem ownerLeaseRowPotential_nonneg {n : ℕ} (q t : ℝ) (xs : List (EvalPiece n × ℝ)) :
    0 ≤ ownerLeaseRowPotential q t xs := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨entry,he,rfl⟩ := List.mem_map.mp hx
  exact le_trans (by norm_num) (ownerCalendarLease_one_le q t entry.2)

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- An annotated row is only a proof witness for actual runtime pieces.
Unregistered pieces retain one finite stored-key witness; registered pieces
retain their actual inclusive deadline. -/
def OwnerLeaseRowsValid (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F)
    (row : List (EvalPiece (I.familySize f) × ℝ)) : Prop :=
  ∀ p upper, (p,upper) ∈ row → match p with
    | .unreg lo hi => OwnerRunLease D cert hmst I st f lo hi upper
    | .reg pos => st.registered (I.familyOrder f pos) = true ∧
        st.deadline (I.familyOrder f pos) = (upper : WithTop ℝ)

 theorem OwnerLeaseRowsValid.cons (I : OwnerSchedulerIndex D cert hmst)
    {st : OwnerSchedulerState D cert hmst I} {f : Fin I.F}
    {row : List (EvalPiece (I.familySize f) × ℝ)} {p : EvalPiece (I.familySize f)} {upper : ℝ}
    (hhead : match p with
      | .unreg lo hi => OwnerRunLease D cert hmst I st f lo hi upper
      | .reg pos => st.registered (I.familyOrder f pos) = true ∧ st.deadline (I.familyOrder f pos) = (upper : WithTop ℝ))
    (hrow : OwnerLeaseRowsValid D cert hmst I st f row) :
    OwnerLeaseRowsValid D cert hmst I st f ((p,upper)::row) := by
  intro q u hq
  rcases List.mem_cons.mp hq with hq | hq
  · obtain ⟨he,hu⟩ := Prod.mk.inj hq
    subst q
    subst u
    exact hhead
  · exact hrow q u hq

 theorem OwnerLeaseRowsValid.append (I : OwnerSchedulerIndex D cert hmst)
    {st : OwnerSchedulerState D cert hmst I} {f : Fin I.F}
    {xs ys : List (EvalPiece (I.familySize f) × ℝ)}
    (hx : OwnerLeaseRowsValid D cert hmst I st f xs) (hy : OwnerLeaseRowsValid D cert hmst I st f ys) :
    OwnerLeaseRowsValid D cert hmst I st f (xs++ys) := by
  intro p u hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hx p u hp
  · exact hy p u hp

 theorem OwnerLeaseRowsValid.reverse (I : OwnerSchedulerIndex D cert hmst)
    {st : OwnerSchedulerState D cert hmst I} {f : Fin I.F}
    {xs : List (EvalPiece (I.familySize f) × ℝ)} (h : OwnerLeaseRowsValid D cert hmst I st f xs) :
    OwnerLeaseRowsValid D cert hmst I st f xs.reverse := by
  intro p u hp
  exact h p u (List.mem_reverse.mp hp)

 theorem ownerRegisterAtom_leaseRows_valid (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (g : Fin I.F)
    (row : List (EvalPiece (I.familySize g) × ℝ))
    (hrow : OwnerLeaseRowsValid D cert hmst I st g row)
    (hunreg : st.registered (I.familyOrder f pos) = false) :
    OwnerLeaseRowsValid D cert hmst I
      (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 g row := by
  intro p upper hp
  have hh := hrow p upper hp
  cases p with
  | unreg l r => exact OwnerRunLease.mono D cert hmst I hh (ownerRegisterAtom_familyKeys_mono D cert hmst I f right z lo hi pos st)
  | reg q =>
    dsimp only at hh
    have hne : I.familyOrder g q ≠ I.familyOrder f pos := by
      intro he
      rw [he,hunreg] at hh
      cases hh.1
    constructor
    · rw [ownerRegisterAtom_registered,Function.update_of_ne hne]
      exact hh.1
    · rw [ownerRegisterAtom_deadline,Function.update_of_ne hne]
      exact hh.2

 theorem ownerVisitAtomCell_leaseRows_valid (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (left right : ℝ) (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F)
    (row : List (EvalPiece (I.familySize f) × ℝ))
    (hrow : OwnerLeaseRowsValid D cert hmst I st f row) :
    OwnerLeaseRowsValid D cert hmst I (ownerVisitAtomCell D cert hmst I a left right st).val f row := by
  intro p upper hp
  have hh := hrow p upper hp
  cases p with
  | unreg l r => exact OwnerRunLease.mono D cert hmst I hh (ownerVisitAtomCell_familyKeys_mono D cert hmst I a left right st)
  | reg q =>
    rw [ownerVisitAtomCell_registered,ownerVisitAtomCell_deadline]
    exact hh

noncomputable def ownerRegistrationLeaseRow (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f)) :
    List (EvalPiece (I.familySize f) × ℝ) :=
  (if lo < pos.val then [(.unreg lo (pos.val-1),max right (z+I.diameter (I.familyOrder f pos)+I.gap f (pos.val-1)))] else []) ++
  [(.reg pos,z+I.diameter (I.familyOrder f pos))] ++
  (if pos.val < hi then [(.unreg (pos.val+1) hi,max right (z+I.diameter (I.familyOrder f pos)+I.gap f pos.val))] else [])

 theorem ownerRegistrationLeaseRow_pieces (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f)) :
    (ownerRegistrationLeaseRow D cert hmst I f right z lo hi pos).map Prod.fst = familySplitPieces lo hi pos := by
  simp only [ownerRegistrationLeaseRow,familySplitPieces,List.map_append]
  split_ifs <;> rfl

 theorem ownerRegistrationLeaseRow_valid (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hready : OwnerStorageReady D cert hmst I st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hlo : lo ≤ pos.val) (hhi : pos.val ≤ hi) (hn : hi < I.familySize f)
    (hbits : ∀ p : Fin (I.familySize f), lo ≤ p.val → p.val ≤ hi → st.registered (I.familyOrder f p) = false) :
    OwnerLeaseRowsValid D cert hmst I (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 f
      (ownerRegistrationLeaseRow D cert hmst I f right z lo hi pos) := by
  have hh := ownerRegisterAtom_run_leases D cert hmst I f right z lo hi pos st hready hstruct hu hlo hhi hn hbits
  intro p upper hp
  simp only [ownerRegistrationLeaseRow,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with (hp | hp) | hp
  · split_ifs at hp with hl
    · have he := List.mem_singleton.mp hp
      obtain ⟨hpEq,huEq⟩ := Prod.mk.inj he
      subst p
      subst upper
      exact hh.1 hl
    · cases hp
  · obtain ⟨hpEq,huEq⟩ := Prod.mk.inj hp
    subst p
    subst upper
    constructor
    · rw [ownerRegisterAtom_registered,Function.update_self]
    · rw [ownerRegisterAtom_deadline,Function.update_self]
  · split_ifs at hp with hr
    · have he := List.mem_singleton.mp hp
      obtain ⟨hpEq,huEq⟩ := Prod.mk.inj he
      subst p
      subst upper
      exact hh.2 hr
    · cases hp

/-- The exact annotated replacement row consumes only the registering
atom's lifetime and its two genuine neighboring-gap resources. -/
theorem ownerRegistrationLeaseRow_potential (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (left right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (hw : right = left + I.width f) (hz : z ≤ right) :
    ownerLeaseRowPotential (I.width f) left (ownerRegistrationLeaseRow D cert hmst I f right z lo hi pos) ≤
      8 + 3 * (I.diameter (I.familyOrder f pos) / I.width (I.familyOf (I.familyOrder f pos))) +
        ownerAtomBoundaryBudget D cert hmst I (I.familyOrder f pos) := by
  have hsplit := ownerCalendarLease_split_birth (I.width f) left right z (I.diameter (I.familyOrder f pos))
    (I.gap f (pos.val-1)) (I.gap f pos.val) (decide (lo < pos.val)) (decide (pos.val < hi))
    (I.width_pos f) hw hz (I.diameter_nonneg _) (I.gap_nonneg _ _) (I.gap_nonneg _ _)
  simp only [decide_eq_true_eq] at hsplit
  have hp : ownerLeaseRowPotential (I.width f) left (ownerRegistrationLeaseRow D cert hmst I f right z lo hi pos) =
      (if lo < pos.val then ownerCalendarLease (I.width f) left
        (max right (z+I.diameter (I.familyOrder f pos)+I.gap f (pos.val-1))) else 0) +
      ownerCalendarLease (I.width f) left (z+I.diameter (I.familyOrder f pos)) +
      (if pos.val < hi then ownerCalendarLease (I.width f) left
        (max right (z+I.diameter (I.familyOrder f pos)+I.gap f pos.val)) else 0) := by
    unfold ownerRegistrationLeaseRow
    rw [ownerLeaseRowPotential_append,ownerLeaseRowPotential_append]
    split_ifs <;> simp [ownerLeaseRowPotential]
  have hb := ownerAtomBoundaryBudget_offer D cert hmst I f pos
  rw [add_div] at hb
  have hl : 0 ≤ I.gap f (pos.val-1) / I.width f := div_nonneg (I.gap_nonneg _ _) (I.width_pos _).le
  have hr : 0 ≤ I.gap f pos.val / I.width f := div_nonneg (I.gap_nonneg _ _) (I.width_pos _).le
  have hg : (if lo < pos.val then I.gap f (pos.val-1)/I.width f else 0) +
      (if pos.val < hi then I.gap f pos.val/I.width f else 0) ≤
      ownerAtomBoundaryBudget D cert hmst I (I.familyOrder f pos) := by
    by_cases hpos : 0 < pos.val <;> by_cases hleft : lo < pos.val <;> by_cases hright : pos.val < hi
    all_goals
      simp only [hpos,hleft,hright,↓reduceIte,zero_div] at hb ⊢
      first | omega | linarith
  rw [hp,I.familyOf_order]
  linarith

noncomputable def ownerHistoryWork {I : OwnerSchedulerIndex D cert hmst} :
    List (OwnerSchedulerEvent D cert hmst I) → ℕ
  | [] => 0
  | .query _ _ _ _ _ _ :: rest => 1 + ownerHistoryWork rest
  | .visit _ _ _ :: rest => 1 + ownerHistoryWork rest
  | .registration _ _ _ _ _ _ :: rest => ownerHistoryWork rest

 theorem ownerHistoryWork_append {I : OwnerSchedulerIndex D cert hmst}
    (xs ys : List (OwnerSchedulerEvent D cert hmst I)) :
    ownerHistoryWork D cert hmst (xs++ys) = ownerHistoryWork D cert hmst xs + ownerHistoryWork D cert hmst ys := by
  induction xs with
  | nil => simp [ownerHistoryWork]
  | cons e rest ih => cases e <;> simp only [List.cons_append,ownerHistoryWork,ih] <;> omega

end SSSP.Auxiliary

