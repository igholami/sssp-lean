import SSSP.Auxiliary.OwnerFamilyCoverage
import SSSP.Auxiliary.OwnerSchedulerCore
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation

def FamilyPiecesCover {n : ℕ} (ps : List (EvalPiece n)) (i : Fin n) : Prop :=
  ∃ p ∈ ps, FamilyPieceCovers p i

theorem familyPiecesCover_append {n : ℕ} (xs ys : List (EvalPiece n)) (i : Fin n) :
    FamilyPiecesCover (xs++ys) i ↔ FamilyPiecesCover xs i ∨ FamilyPiecesCover ys i := by
  simp [FamilyPiecesCover,or_and_right,exists_or]

theorem familyPiecesCover_split {n : ℕ} (pre rest : List (EvalPiece n)) (lo hi : ℕ) (pos i : Fin n)
    (hl : lo ≤ pos.val) (hr : pos.val ≤ hi) :
    FamilyPiecesCover (pre ++ familySplitPieces lo hi pos ++ rest) i ↔
      FamilyPiecesCover (pre ++ (.unreg lo hi :: rest)) i := by
  simp only [familyPiecesCover_append]
  have hh := familySplitPieces_covers_iff lo hi pos i hl hr
  change (FamilyPiecesCover pre i ∨ FamilyPiecesCover (familySplitPieces lo hi pos) i) ∨
    FamilyPiecesCover rest i ↔ _
  rw [show FamilyPiecesCover (familySplitPieces lo hi pos) i ↔ FamilyPieceCovers (.unreg lo hi) i from hh]
  simp [FamilyPiecesCover]
  exact or_assoc

theorem familyPiecesCover_head_disjoint {n : ℕ} (pre rest : List (EvalPiece n))
    (head : EvalPiece n) (i : Fin n)
    (ho : (pre ++ head :: rest).Pairwise (fun p q => familyPieceHi p < familyPieceLo q))
    (hi : FamilyPieceCovers head i) :
    ¬ FamilyPiecesCover pre i ∧ ¬ FamilyPiecesCover rest i := by
  have hh := List.pairwise_append.mp ho
  constructor
  · rintro ⟨p,hp,hpi⟩
    have hx := hh.2.2 p hp head (List.mem_cons_self ..)
    unfold FamilyPieceCovers at hi hpi
    omega
  · rintro ⟨p,hp,hpi⟩
    have hx := (List.pairwise_cons.mp hh.2.1).1 p hp
    unfold FamilyPieceCovers at hi hpi
    omega

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Covered atoms are represented by their actual family-order positions. -/
def OwnerFamilyCovered (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (ps : List (EvalPiece (I.familySize f))) (a : Fin I.A) : Prop :=
  ∃ i : Fin (I.familySize f), I.familyOrder f i = a ∧ FamilyPiecesCover ps i

theorem ownerFamilyCovered_family (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (ps : List (EvalPiece (I.familySize f))) (a : Fin I.A)
    (h : OwnerFamilyCovered D cert hmst I f ps a) : I.familyOf a = f := by
  obtain ⟨i,rfl,_⟩ := h
  exact I.familyOf_order f i

theorem ownerFamilyCovered_split (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (pre rest : List (EvalPiece (I.familySize f))) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (a : Fin I.A) (hl : lo ≤ pos.val) (hr : pos.val ≤ hi) :
    OwnerFamilyCovered D cert hmst I f (pre ++ familySplitPieces lo hi pos ++ rest) a ↔
      OwnerFamilyCovered D cert hmst I f (pre ++ .unreg lo hi :: rest) a := by
  unfold OwnerFamilyCovered
  simp_rw [familyPiecesCover_split pre rest lo hi pos _ hl hr]

theorem ownerFamilyCovered_head_disjoint (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (pre rest : List (EvalPiece (I.familySize f))) (head : EvalPiece (I.familySize f)) (a : Fin I.A)
    (ho : (pre ++ head :: rest).Pairwise (fun p q => familyPieceHi p < familyPieceLo q))
    (ha : OwnerFamilyCovered D cert hmst I f [head] a) :
    ¬ OwnerFamilyCovered D cert hmst I f pre a ∧ ¬ OwnerFamilyCovered D cert hmst I f rest a := by
  obtain ⟨i,hi,p,hp,hpi⟩ := ha
  have he : p = head := List.mem_singleton.mp hp
  subst p
  have hd := familyPiecesCover_head_disjoint pre rest head i ho hpi
  constructor
  · rintro ⟨j,hj,hcov⟩
    have he := I.familyOrder_inj f (hj.trans hi.symm)
    subst j
    exact hd.1 hcov
  · rintro ⟨j,hj,hcov⟩
    have he := I.familyOrder_inj f (hj.trans hi.symm)
    subst j
    exact hd.2 hcov

theorem ownerFamilyCovered_append (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (xs ys : List (EvalPiece (I.familySize f))) (a : Fin I.A) :
    OwnerFamilyCovered D cert hmst I f (xs++ys) a ↔
      OwnerFamilyCovered D cert hmst I f xs a ∨ OwnerFamilyCovered D cert hmst I f ys a := by
  unfold OwnerFamilyCovered
  simp only [familyPiecesCover_append,and_or_left,exists_or]

theorem ownerFamilyCovered_unreg (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (lo hi : ℕ) (a : Fin I.A) :
    OwnerFamilyCovered D cert hmst I f [.unreg lo hi] a ↔
      I.familyOf a = f ∧ lo ≤ (I.familyPos a).val ∧ (I.familyPos a).val ≤ hi := by
  constructor
  · intro h
    have hfa := ownerFamilyCovered_family D cert hmst I f _ a h
    obtain ⟨p,hp,pc,hpc,hcov⟩ := h
    have hpc' : pc = .unreg lo hi := List.mem_singleton.mp hpc
    subst pc
    have hpos : (I.familyPos a).val = p.val := by
      subst f
      have he : I.familyPos a = p := I.familyOrder_inj _ ((I.familyPos_spec a).trans hp.symm)
      exact congrArg Fin.val he
    change lo ≤ p.val ∧ p.val ≤ hi at hcov
    exact ⟨hfa,by omega,by omega⟩
  · rintro ⟨hfa,hlo,hhi⟩
    subst f
    exact ⟨I.familyPos a,I.familyPos_spec a,.unreg lo hi,List.mem_singleton_self _,hlo,hhi⟩

theorem ownerFamilyCovered_reg (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (pos : Fin (I.familySize f)) (a : Fin I.A) :
    OwnerFamilyCovered D cert hmst I f [.reg pos] a ↔ a = I.familyOrder f pos := by
  constructor
  · rintro ⟨p,hp,pc,hpc,hcov⟩
    have he : pc = .reg pos := List.mem_singleton.mp hpc
    subst pc
    have he : p = pos := Fin.ext (by change pos.val ≤ p.val ∧ p.val ≤ pos.val at hcov; omega)
    subst p
    exact hp.symm
  · intro ha
    subst a
    exact ⟨pos,rfl,.reg pos,List.mem_singleton_self _,le_refl _,le_refl _⟩

/-- The cursor's two temporal frontiers, independent of evaluator state. -/
structure OwnerCursorPhases (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (left right : ℝ) (doneRev todoPieces : List (EvalPiece (I.familySize f)))
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) : Prop where
  todo : ∀ a, OwnerFamilyCovered D cert hmst I f todoPieces a → eligible a ∧ clock a = left
  done : ∀ a, OwnerFamilyCovered D cert hmst I f doneRev.reverse a → clock a = right
  coverage : ∀ a, eligible a → I.familyOf a = f →
    OwnerFamilyCovered D cert hmst I f (doneRev.reverse ++ todoPieces) a
  active : ∀ a, OwnerFamilyCovered D cert hmst I f (doneRev.reverse ++ todoPieces) a → eligible a

theorem OwnerCursorPhases.split (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (left right : ℝ) (doneRev rest : List (EvalPiece (I.familySize f))) (lo hi : ℕ)
    (pos : Fin (I.familySize f)) (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (hp : OwnerCursorPhases D cert hmst I f left right doneRev (.unreg lo hi :: rest) eligible clock)
    (hl : lo ≤ pos.val) (hr : pos.val ≤ hi) :
    OwnerCursorPhases D cert hmst I f left right doneRev (familySplitPieces lo hi pos ++ rest) eligible clock := by
  constructor
  · intro a ha
    have hh : OwnerFamilyCovered D cert hmst I f (familySplitPieces lo hi pos ++ rest) a ↔
        OwnerFamilyCovered D cert hmst I f (.unreg lo hi :: rest) a := by
      simpa only [List.nil_append] using (ownerFamilyCovered_split D cert hmst I f [] rest lo hi pos a hl hr)
    exact hp.todo a (hh.mp ha)
  · exact hp.done
  · intro a he hf
    simpa only [List.append_assoc] using
      (ownerFamilyCovered_split D cert hmst I f doneRev.reverse rest lo hi pos a hl hr).mpr (hp.coverage a he hf)

  · intro a ha
    apply hp.active a
    exact (ownerFamilyCovered_split D cert hmst I f doneRev.reverse rest lo hi pos a hl hr).mp
      (by simpa only [List.append_assoc] using ha)

theorem OwnerCursorPhases.keep_head (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (left right : ℝ) (doneRev rest : List (EvalPiece (I.familySize f))) (head : EvalPiece (I.familySize f))
    (eligible : Fin I.A → Prop) (clock clock' : Fin I.A → ℝ)
    (hp : OwnerCursorPhases D cert hmst I f left right doneRev (head::rest) eligible clock)
    (hdisj : ∀ a, OwnerFamilyCovered D cert hmst I f [head] a →
      ¬ OwnerFamilyCovered D cert hmst I f rest a)
    (hhead : ∀ a, OwnerFamilyCovered D cert hmst I f [head] a → clock' a = right)
    (hother : ∀ a, ¬ OwnerFamilyCovered D cert hmst I f [head] a → clock' a = clock a) :
    OwnerCursorPhases D cert hmst I f left right (head::doneRev) rest eligible clock' := by
  constructor
  · intro a ha
    have hn : ¬ OwnerFamilyCovered D cert hmst I f [head] a := fun h => hdisj a h ha
    have hh := hp.todo a ((ownerFamilyCovered_append D cert hmst I f [head] rest a).mpr (Or.inr ha))
    exact ⟨hh.1,(hother a hn).trans hh.2⟩
  · intro a ha
    rw [List.reverse_cons,ownerFamilyCovered_append] at ha
    rcases ha with ha | ha
    · by_cases hcov : OwnerFamilyCovered D cert hmst I f [head] a
      · exact hhead a hcov
      · exact (hother a hcov).trans (hp.done a ha)
    · exact hhead a ha
  · intro a he hf
    have hh := hp.coverage a he hf
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hh

  · intro a ha
    apply hp.active a
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ha

theorem OwnerCursorPhases.drop_head (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (left right : ℝ) (doneRev rest : List (EvalPiece (I.familySize f))) (head : EvalPiece (I.familySize f))
    (eligible : Fin I.A → Prop) (clock clock' : Fin I.A → ℝ)
    (hp : OwnerCursorPhases D cert hmst I f left right doneRev (head::rest) eligible clock)
    (hdisj : ∀ a, OwnerFamilyCovered D cert hmst I f [head] a →
      ¬ OwnerFamilyCovered D cert hmst I f rest a)
    (hother : ∀ a, ¬ OwnerFamilyCovered D cert hmst I f [head] a → clock' a = clock a)
    (hdone : ∀ a, OwnerFamilyCovered D cert hmst I f doneRev.reverse a →
      ¬ OwnerFamilyCovered D cert hmst I f [head] a) :
    OwnerCursorPhases D cert hmst I f left right doneRev rest
      (fun a => eligible a ∧ ¬ OwnerFamilyCovered D cert hmst I f [head] a) clock' := by
  constructor
  · intro a ha
    have hn : ¬ OwnerFamilyCovered D cert hmst I f [head] a := fun h => hdisj a h ha
    have hh := hp.todo a ((ownerFamilyCovered_append D cert hmst I f [head] rest a).mpr (Or.inr ha))
    exact ⟨⟨hh.1,hn⟩,(hother a hn).trans hh.2⟩
  · intro a ha
    exact (hother a (hdone a ha)).trans (hp.done a ha)
  · intro a he hf
    have hh := (ownerFamilyCovered_append D cert hmst I f doneRev.reverse (head::rest) a).mp (hp.coverage a he.1 hf)
    apply (ownerFamilyCovered_append D cert hmst I f doneRev.reverse rest a).mpr
    rcases hh with hh | hh
    · exact Or.inl hh
    · have hx := (ownerFamilyCovered_append D cert hmst I f [head] rest a).mp hh
      exact Or.inr (hx.resolve_left he.2)

  · intro a ha
    have hx := (ownerFamilyCovered_append D cert hmst I f doneRev.reverse rest a).mp ha
    have hold : OwnerFamilyCovered D cert hmst I f (doneRev.reverse ++ head::rest) a := by
      apply (ownerFamilyCovered_append D cert hmst I f doneRev.reverse (head::rest) a).mpr
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr ((ownerFamilyCovered_append D cert hmst I f [head] rest a).mpr (Or.inr hx))
    refine ⟨hp.active a hold,?_⟩
    rcases hx with hx | hx
    · exact hdone a hx
    · intro hh
      exact hdisj a hh hx

end SSSP.Auxiliary
