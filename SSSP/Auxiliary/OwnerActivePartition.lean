import SSSP.Auxiliary.OwnerActivationTemporal
import SSSP.Auxiliary.OwnerInitialPieces
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerActivePartition (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (eligible : Fin I.A → Prop) : Prop :=
  ∀ f a, OwnerFamilyCovered D cert hmst I f (st.pieces f) a ↔ eligible a ∧ I.familyOf a = f

theorem ownerRunActivation_pieces_other (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (st : OwnerSchedulerState D cert hmst I)
    (f : Fin I.F) (hf : f ≠ cell.family) :
    (ownerRunActivation D cert hmst I cell st).val.pieces f = st.pieces f := by
  simp only [ownerRunActivation,Comp.bind_val',Comp.emit_val,Function.update_of_ne hf]
  rw [ownerScanFamily_statePieces]

theorem ownerActivation_activePartition (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hi : OwnerActivePartition D cert hmst I st eligible)
    (eligible' : Fin I.A → Prop) (clock' : Fin I.A → ℝ)
    (hphase : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right
      ((ownerRunActivation D cert hmst I cell st).val.pieces cell.family).reverse [] eligible' clock')
    (houtside : ∀ a, I.familyOf a ≠ cell.family → clock' a = clock a ∧ (eligible' a ↔ eligible a)) :
    OwnerActivePartition D cert hmst I (ownerRunActivation D cert hmst I cell st).val eligible' := by
  intro f a
  by_cases hf : f = cell.family
  · subst f
    constructor
    · intro ha
      refine ⟨hphase.active a ?_,ownerFamilyCovered_family D cert hmst I _ _ a ha⟩
      simpa only [List.reverse_reverse,List.append_nil] using ha
    · intro ha
      simpa only [List.reverse_reverse,List.append_nil] using hphase.coverage a ha.1 ha.2
  · rw [ownerRunActivation_pieces_other D cert hmst I cell st f hf,hi f a]
    constructor
    · intro ha
      exact ⟨(houtside a (fun he => hf (ha.2.symm.trans he))).2.mpr ha.1,ha.2⟩
    · intro ha
      exact ⟨(houtside a (fun he => hf (ha.2.symm.trans he))).2.mp ha.1,ha.2⟩
theorem ownerInitialize_activePartition (I : OwnerSchedulerIndex D cert hmst) :
    OwnerActivePartition D cert hmst I (ownerInitialize D cert hmst I).val (fun _ => True) := by
  intro f a
  rw [ownerInitialize_pieces,ownerFamilyCovered_unreg]
  constructor
  · intro h
    exact ⟨trivial,h.1⟩
  · intro h
    have hf := h.2
    subst f
    exact ⟨rfl,Nat.zero_le _,by have := (I.familyPos a).isLt; omega⟩

theorem ownerCursorPhases_initial (I : OwnerSchedulerIndex D cert hmst)
    (cell : OwnerFamilyActivation I.F) (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (hp : OwnerActivePartition D cert hmst I st eligible)
    (hclock : ∀ a, eligible a → I.familyOf a = cell.family → clock a = cell.left) :
    OwnerCursorPhases D cert hmst I cell.family cell.left cell.right [] (st.pieces cell.family) eligible clock := by
  constructor
  · intro a ha
    have h := (hp cell.family a).mp ha
    exact ⟨h.1,hclock a h.1 h.2⟩
  · intro a ha
    obtain ⟨i,hi,p,hp,hcov⟩ := ha
    cases hp
  · intro a ha hf
    simpa only [List.reverse_nil,List.nil_append] using (hp cell.family a).mpr ⟨ha,hf⟩
  · intro a ha
    apply ((hp cell.family a).mp _).1
    simpa only [List.reverse_nil,List.nil_append] using ha

end SSSP.Auxiliary
