import SSSP.Auxiliary.OwnerFamilyStructural
import SSSP.Auxiliary.OwnerSchedulerStructural
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Uniform concrete operation constants of the implemented two-level SFM. -/
theorem ownerSFM_decrease_constant : splitFindminSFM.decCost ≤ 5000 := by change 115 ≤ 5000; decide
theorem ownerSFM_find_constant : splitFindminSFM.findCost ≤ 5000 := by change 9 ≤ 5000; decide

/-- A native posting performs one actual local decrease, at most one local
query and one family decrease, and the recorded array/word operations. -/
theorem ownerPostPending_cost (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hloc : OwnerLocalStructural D cert hmst I st)
    (cuts : ∀ f : Fin I.F, Finset ℕ) (hfam : OwnerFamilySFMInv D cert hmst I st cuts) :
    (ownerPostPending D cert hmst I v value st).cost ≤ 16000 := by
  unfold ownerPostPending
  split_ifs with hv
  · simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases hs : st.localState (I.atomOfVertex v hv) with
    | none => simp only [Comp.pure_cost]; omega
    | some localSt =>
      let a := I.atomOfVertex v hv
      let localSt' := (decreaseLeaf (I.native v hv) (value : WithTop ℝ) localSt).val
      obtain ⟨lcuts,ghost,hsinv,hghost⟩ := hloc a localSt hs
      have hdec := decreaseLeaf_spec hsinv (I.native v hv) (value : WithTop ℝ)
      have hcdec := hdec.2.2.2.2.2.2.2.1
      have hsnew : StructInv (I.bundle a).onh lcuts localSt' (fun _ => False) := hdec.1
      simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      cases hr : st.registered a
      · simp only [hr,Bool.false_eq_true,↓reduceIte,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
        cases hf : st.familySFM (I.familyOf a) with
        | none => simp only [Comp.pure_cost]; omega
        | some fam =>
          let query := (⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one (I.localN_pos a)⟩ : Fin (I.bundle a).cap.D.N)
          let key := (splitFindminSFM.findMin localSt'.sfm query).val
          have hfind := (splitFindminSFM.findMin_spec localSt'.sfm
            (fun p => localSt'.tent ((I.bundle a).onh.posLeaf p)) lcuts query hsnew.vc hsnew.sfm_valid).2
          have hfdec := (splitFindminSFM.decrease_cost fam (st.familyKeys (I.familyOf a))
            (cuts (I.familyOf a)) (I.familyPos a) key.key
            (hfam.vc _) (hfam.valid _ fam hf)).1
          dsimp only [a,localSt',query,key] at hfind hfdec
          have hcf := ownerSFM_find_constant
          have hcd := ownerSFM_decrease_constant
          simp only [Comp.bind_cost',Comp.emitN_cost,KeyEntry.compWithTopMin_cost,Comp.emit_val]
          omega
      · simp only [hr,↓reduceIte,Comp.pure_cost]
        omega
  · simp only [Comp.pure_cost]; omega

theorem ownerPostOfferList_cost (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (hloc : OwnerLocalStructural D cert hmst I st)
    (cuts : ∀ f : Fin I.F, Finset ℕ) (hfam : OwnerFamilySFMInv D cert hmst I st cuts) :
    (ownerPostOfferList D cert hmst I offers st).cost ≤ 16000 * offers.length := by
  induction offers generalizing st with
  | nil => simp [ownerPostOfferList]
  | cons offer rest ih =>
    have hc := ownerPostPending_cost D cert hmst I offer.1 offer.2 st hloc cuts hfam
    have hr := ih (ownerPostPending D cert hmst I offer.1 offer.2 st).val
      (ownerPostPending_localStructural D cert hmst I _ _ st hloc)
      (ownerPostPending_familySFMInv D cert hmst I _ _ st cuts hfam)
    simp only [ownerPostOfferList,Comp.bind_cost',List.length_cons]
    omega

/-- Every emitted copy scans exactly its physical adjacency list. This bound is
on the recorded scans and the actual generated native postings. -/
theorem ownerProcessEmissionLog_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (events : EmissionLog (I.bundle a).cap.D)
    (st : OwnerSchedulerState D cert hmst I)
    (hloc : OwnerLocalStructural D cert hmst I st)
    (cuts : ∀ f : Fin I.F, Finset ℕ) (hfam : OwnerFamilySFMInv D cert hmst I st cuts) :
    (ownerProcessEmissionLog D cert hmst I a events st).cost ≤
      16043 * (events.map (fun ev => ((auxGraph D cert).adj ((I.bundle a).cap.D.proj ev.1)).length)).sum := by
  induction events generalizing st with
  | nil => simp [ownerProcessEmissionLog]
  | cons event rest ih =>
    let scan := scanOwnerExits D cert I.exitIndex ((I.bundle a).cap.D.proj event.1) event.2
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)) []
    have hscan := scanOwnerExits_cost_le D cert I.exitIndex ((I.bundle a).cap.D.proj event.1) event.2
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)) []
    have hlen : scan.val.length ≤ ((auxGraph D cert).adj ((I.bundle a).cap.D.proj event.1)).length := by
      rw [scanOwnerExits_val]
      simp only [List.length_append,List.length_reverse,List.length_nil,add_zero]
      exact List.length_filterMap_le _ _
    have hpost := ownerPostOfferList_cost D cert hmst I scan.val st hloc cuts hfam
    have hr := ih (ownerPostOfferList D cert hmst I scan.val st).val
      (ownerPostOfferList_localStructural D cert hmst I _ st hloc)
      (ownerPostOfferList_familySFMInv D cert hmst I _ st cuts hfam)
    dsimp only [scan] at hpost hr hlen
    simp only [ownerProcessEmissionLog,Comp.bind_cost',List.map_cons,List.sum_cons]
    omega
end SSSP.Auxiliary
