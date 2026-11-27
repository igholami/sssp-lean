import SSSP.Auxiliary.OwnerLeaseCursor
import SSSP.Auxiliary.OwnerInitialFamilyLeases
import SSSP.Auxiliary.OwnerInitialPieces
import SSSP.Auxiliary.OwnerEventCostInterpreter
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

abbrev OwnerLeaseRows (I : OwnerSchedulerIndex D cert hmst) :=
  ∀ f : Fin I.F, List (EvalPiece (I.familySize f) × ℝ)

noncomputable def ownerPieceClock (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (clock : Fin I.A → ℝ) (piece : EvalPiece (I.familySize f)) : ℝ :=
  if h : familyPieceLo piece < I.familySize f then clock (I.familyOrder f ⟨familyPieceLo piece,h⟩) else 0

noncomputable def ownerLeaseRowAtClock (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (clock : Fin I.A → ℝ) (row : List (EvalPiece (I.familySize f) × ℝ)) : ℝ :=
  (row.map (fun entry => ownerCalendarLease (I.width f) (ownerPieceClock D cert hmst I f clock entry.1) entry.2)).sum

noncomputable def ownerGlobalLeasePotential (I : OwnerSchedulerIndex D cert hmst)
    (rows : OwnerLeaseRows D cert hmst I) (clock : Fin I.A → ℝ) : ℝ :=
  ∑ f : Fin I.F, ownerLeaseRowAtClock D cert hmst I f clock (rows f)

def OwnerLeaseAnnotations (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (rows : OwnerLeaseRows D cert hmst I) : Prop :=
  ∀ f, (rows f).map Prod.fst = st.pieces f ∧ OwnerLeaseRowsValid D cert hmst I st f (rows f)

 theorem ownerFamilyCovered_piece_start (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (piece : EvalPiece (I.familySize f)) (cuts : Finset ℕ)
    (hp : FamilyPieceValid cuts piece) :
    ∃ i : Fin (I.familySize f), i.val = familyPieceLo piece ∧
      OwnerFamilyCovered D cert hmst I f [piece] (I.familyOrder f i) := by
  have hb := hp.bounds
  let i : Fin (I.familySize f) := ⟨familyPieceLo piece,lt_of_le_of_lt hb.1 hb.2⟩
  exact ⟨i,rfl,i,rfl,piece,List.mem_singleton_self _,le_refl _,hb.1⟩

 theorem ownerLeaseRowAtClock_uniform (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (clock : Fin I.A → ℝ) (t : ℝ) (row : List (EvalPiece (I.familySize f) × ℝ)) (cuts : Finset ℕ)
    (hp : FamilyPiecesValid cuts (row.map Prod.fst))
    (ht : ∀ a, OwnerFamilyCovered D cert hmst I f (row.map Prod.fst) a → clock a = t) :
    ownerLeaseRowAtClock D cert hmst I f clock row = ownerLeaseRowPotential (I.width f) t row := by
  unfold ownerLeaseRowAtClock ownerLeaseRowPotential
  congr 1
  apply List.map_congr_left
  intro entry he
  have hm : entry.1 ∈ row.map Prod.fst := List.mem_map.mpr ⟨entry,he,rfl⟩
  obtain ⟨i,hi,hcov⟩ := ownerFamilyCovered_piece_start D cert hmst I f entry.1 cuts (hp.wf _ hm)
  have hc : OwnerFamilyCovered D cert hmst I f (row.map Prod.fst) (I.familyOrder f i) := by
    obtain ⟨j,hj,p,hp,hpj⟩ := hcov
    have hpe : p = entry.1 := List.mem_singleton.mp hp
    subst p
    exact ⟨j,hj,entry.1,hm,hpj⟩
  have hb := (hp.wf _ hm).bounds
  have hlt : familyPieceLo entry.1 < I.familySize f := lt_of_le_of_lt hb.1 hb.2
  have heq : (⟨familyPieceLo entry.1,hlt⟩ : Fin (I.familySize f)) = i := Fin.ext hi.symm
  rw [ownerPieceClock,dif_pos hlt,heq,ht _ hc]

 theorem ownerLeaseRowAtClock_outside (I : OwnerSchedulerIndex D cert hmst) (f g : Fin I.F)
    (clock clock' : Fin I.A → ℝ) (hgf : g ≠ f)
    (hc : ∀ a, I.familyOf a ≠ f → clock' a = clock a)
    (row : List (EvalPiece (I.familySize g) × ℝ)) :
    ownerLeaseRowAtClock D cert hmst I g clock' row = ownerLeaseRowAtClock D cert hmst I g clock row := by
  unfold ownerLeaseRowAtClock
  congr 1
  apply List.map_congr_left
  intro entry he
  unfold ownerPieceClock
  split_ifs
  · rw [hc _ (by rw [I.familyOf_order]; exact hgf)]
  · rfl

 theorem ownerGlobalLeasePotential_nonneg (I : OwnerSchedulerIndex D cert hmst)
    (rows : OwnerLeaseRows D cert hmst I) (clock : Fin I.A → ℝ) :
    0 ≤ ownerGlobalLeasePotential D cert hmst I rows clock := by
  apply Finset.sum_nonneg
  intro f hf
  apply List.sum_nonneg
  intro x hx
  obtain ⟨entry,he,rfl⟩ := List.mem_map.mp hx
  exact (by norm_num : (0 : ℝ) ≤ 1).trans (ownerCalendarLease_one_le _ _ _)

 theorem ownerGlobalLeasePotential_update (I : OwnerSchedulerIndex D cert hmst)
    (rows : OwnerLeaseRows D cert hmst I) (clock clock' : Fin I.A → ℝ) (f : Fin I.F)
    (row : List (EvalPiece (I.familySize f) × ℝ))
    (hc : ∀ a, I.familyOf a ≠ f → clock' a = clock a) :
    ownerGlobalLeasePotential D cert hmst I (Function.update rows f row) clock' +
      ownerLeaseRowAtClock D cert hmst I f clock (rows f) =
    ownerGlobalLeasePotential D cert hmst I rows clock + ownerLeaseRowAtClock D cert hmst I f clock' row := by
  let old := fun g : Fin I.F => ownerLeaseRowAtClock D cert hmst I g clock (rows g)
  have he : (fun g : Fin I.F => ownerLeaseRowAtClock D cert hmst I g clock' (Function.update rows f row g)) =
      Function.update old f (ownerLeaseRowAtClock D cert hmst I f clock' row) := by
    funext g
    by_cases hg : g = f
    · subst g; simp only [Function.update_self]
    · simp only [Function.update_of_ne hg]
      exact ownerLeaseRowAtClock_outside D cert hmst I f g clock clock' hg hc (rows g)
  unfold ownerGlobalLeasePotential
  rw [he,Finset.sum_update_of_mem (Finset.mem_univ f),Finset.sdiff_singleton_eq_erase]
  have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin I.F)) old (Finset.mem_univ f)
  change _ + old f = (∑ g : Fin I.F, old g) + _
  linarith

 theorem ownerRunActivation_deadline_outside (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I)
    (a : Fin I.A) (ha : I.familyOf a ≠ cell.family) :
    (ownerRunActivation D cert hmst I cell st).val.deadline a = st.deadline a := by
  apply ownerScanFamily_projection D cert hmst I cell.family cell.left cell.right (fun s => s.deadline a)
  · intro pos s
    exact congrFun (ownerVisitAtomCell_deadline D cert hmst I _ _ _ s) a
  · intro z lo hi pos s
    rw [ownerRegisterAtom_deadline,Function.update_of_ne]
    intro he
    apply ha
    rw [he,I.familyOf_order]

 theorem ownerRunActivation_leaseRows_valid_outside (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I)
    (g : Fin I.F) (hgf : g ≠ cell.family) (row : List (EvalPiece (I.familySize g) × ℝ))
    (hv : OwnerLeaseRowsValid D cert hmst I st g row) :
    OwnerLeaseRowsValid D cert hmst I (ownerRunActivation D cert hmst I cell st).val g row := by
  intro piece upper hp
  have hh := hv piece upper hp
  cases piece with
  | unreg lo hi => exact OwnerRunLease.mono D cert hmst I hh (ownerRunActivation_familyKeys_mono D cert hmst I cell st)
  | reg pos =>
    dsimp only at hh ⊢
    have hne : I.familyOf (I.familyOrder g pos) ≠ cell.family := by rw [I.familyOf_order]; exact hgf
    have hreg := ownerScanFamily_registered_outside D cert hmst I cell.family cell.left cell.right
      (4*I.familySize cell.family+2) [] (st.pieces cell.family) st (I.familyOrder g pos) hne
    rw [ownerRunActivation_deadline_outside D cert hmst I cell st _ hne]
    constructor
    · exact hreg.trans hh.1
    · exact hh.2

noncomputable def ownerInitialLeaseRows (I : OwnerSchedulerIndex D cert hmst) : OwnerLeaseRows D cert hmst I :=
  fun f => [(.unreg 0 (I.familySize f - 1),familyHorizon D cert (I.familyID f).1 (I.familyID f).2)]

 theorem ownerInitialLeaseRows_valid (I : OwnerSchedulerIndex D cert hmst) :
    OwnerLeaseAnnotations D cert hmst I (ownerInitialize D cert hmst I).val (ownerInitialLeaseRows D cert hmst I) := by
  intro f
  constructor
  · simp only [ownerInitialLeaseRows,List.map_cons,List.map_nil,ownerInitialize_pieces]
  · intro p upper hp
    have he := List.mem_singleton.mp hp
    obtain ⟨he,hu⟩ := Prod.mk.inj he
    subst p
    subst upper
    exact ⟨⟨0,I.familySize_pos f⟩,le_refl _,Nat.zero_le _,ownerInitialize_familyKey_le_horizon D cert hmst I f _⟩

@[simp] theorem ownerPieceClock_zero (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F)
    (piece : EvalPiece (I.familySize f)) : ownerPieceClock D cert hmst I f (fun _ => 0) piece = 0 := by
  unfold ownerPieceClock
  split_ifs <;> rfl

 theorem ownerInitialLeaseRows_potential (I : OwnerSchedulerIndex D cert hmst) :
    ownerGlobalLeasePotential D cert hmst I (ownerInitialLeaseRows D cert hmst I) (fun _ => 0) ≤
      268 * (G.n : ℝ) := by
  have hh := ownerInitial_calendar_lease_sum D cert hmst I
    (fun f => familyHorizon D cert (I.familyID f).1 (I.familyID f).2) (fun _ => le_refl _)
  simpa only [ownerGlobalLeasePotential,ownerInitialLeaseRows,ownerLeaseRowAtClock,ownerPieceClock_zero,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_self,add_zero] using hh

end SSSP.Auxiliary
