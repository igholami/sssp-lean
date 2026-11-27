import SSSP.Auxiliary.OwnerLeaseCounting
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

set_option maxHeartbeats 0 in
theorem ownerScanFamily_lease_count (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (initialEligible : Fin I.A → Prop) (initialClock : Fin I.A → ℝ)
    (initialState : OwnerSchedulerState D cert hmst I)
    (fuel : ℕ) (doneRev todo : List (EvalPiece (I.familySize cell.family)))
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ f : Fin I.F, Finset ℕ)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (ht : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (hphase : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right doneRev todo eligible clock)
    (hs : OwnerFamilySFMInv D cert hmst I st cuts)
    (hp : FamilyPiecesValid (cuts cell.family) (doneRev.reverse ++ todo))
    (hb : OwnerFamilyRegistration D cert hmst I st cell.family (doneRev.reverse ++ todo))
    (hf : familyCursorWork todo ≤ fuel)
    (houtside : ∀ a, I.familyOf a ≠ cell.family → clock a = initialClock a ∧ (eligible a ↔ initialEligible a))
    (hadvance : OwnerStateAdvance D cert hmst I initialState st)
    (doneRow todoRow : List (EvalPiece (I.familySize cell.family) × ℝ))
    (hDoneMap : doneRow.map Prod.fst = doneRev) (hTodoMap : todoRow.map Prod.fst = todo)
    (hDoneValid : OwnerLeaseRowsValid D cert hmst I st cell.family doneRow)
    (hTodoValid : OwnerLeaseRowsValid D cert hmst I st cell.family todoRow) :
    OwnerLeaseCountResult D cert hmst I cell
      (ownerScanFamily D cert hmst I cell.family cell.left cell.right fuel doneRev todo st).val
      (ownerScanFamily_history D cert hmst I cell.family cell.left cell.right fuel todo st)
      (ownerLeaseRowPotential (I.width cell.family) cell.right doneRow +
        ownerLeaseRowPotential (I.width cell.family) cell.left todoRow) := by
  have hcanonical := (hc.activation_iff m cell).mp hcell
  induction fuel generalizing doneRev todo st cuts eligible clock doneRow todoRow with
  | zero =>
    have hn : todo = [] := (familyCursorWork_eq_zero_iff todo).mp (Nat.eq_zero_of_le_zero hf)
    have hrowNil : todoRow = [] := List.map_eq_nil_iff.mp (hTodoMap.trans hn)
    rw [hn,hrowNil]
    simpa only [ownerLeaseRowPotential,List.map_nil,List.sum_nil,add_zero] using
      ownerLeaseCountResult_done D cert hmst I cell 0 doneRev doneRow st hDoneMap hDoneValid
  | succ fuel ih =>
    cases todo with
    | nil =>
      have hn : todoRow = [] := List.map_eq_nil_iff.mp hTodoMap
      subst todoRow
      simpa only [ownerLeaseRowPotential,List.map_nil,List.sum_nil,add_zero] using
        ownerLeaseCountResult_done D cert hmst I cell (fuel+1) doneRev doneRow st hDoneMap hDoneValid
    | cons piece rest =>
      obtain ⟨upper,restRow,hAnn,hRestMap⟩ := ownerLeaseRows_cons_of_map todoRow piece rest hTodoMap
      subst todoRow
      have hLeaseHead := hTodoValid piece upper (List.mem_cons_self ..)
      have hLeaseRest : OwnerLeaseRowsValid D cert hmst I st cell.family restRow := by
        intro p u hp
        exact hTodoValid p u (List.mem_cons_of_mem _ hp)
      have hworkrest : familyCursorWork rest ≤ fuel := by
        rw [familyCursorWork_cons] at hf
        have := familyPieceWork_pos piece
        omega
      cases piece with
      | unreg lo hi =>
        have hrun := hp.wf (.unreg lo hi) (List.mem_append_right _ (List.mem_cons_self ..))
        have hbounds := hrun.bounds
        have hlo : lo < I.familySize cell.family := by
          change lo ≤ hi ∧ hi < I.familySize cell.family at hbounds
          omega
        obtain ⟨sfm,hslot⟩ := ht.numeric.storage.family_present cell.family
        let key := (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val
        have hunreg := hb (.unreg lo hi) (List.mem_append_right _ (List.mem_cons_self ..))
        have hcovered : ∀ i : Fin (I.familySize cell.family), lo ≤ i.val → i.val ≤ hi →
            OwnerFamilyCovered D cert hmst I cell.family (.unreg lo hi :: rest) (I.familyOrder cell.family i) := by
          intro i hil hih
          exact ⟨i,rfl,.unreg lo hi,List.mem_cons_self ..,hil,hih⟩
        cases hdue : (checkDue cell.left cell.right ⊤ key.key).val with
        | none =>
          have hkeys : ∀ i : Fin (I.familySize cell.family), lo ≤ i.val → i.val ≤ hi →
              (cell.left : WithTop ℝ) ≤ st.familyKeys cell.family i := by
            intro i hil hih
            have htime := (hphase.todo _ (hcovered i hil hih)).2
            have hk := ht.numeric.keyClean _ (hunreg i hil hih)
            rw [ownerFamily_key_order,htime] at hk
            exact hk
          have hright := ownerFamily_no_due_keys D cert hmst I cell.family cell.left cell.right lo hi hlo st
            (cuts cell.family) sfm (hs.valid _ sfm hslot) (hs.vc _) hrun hkeys hdue
          let clock' := ownerAdvanceRunClock D cert hmst I cell.family lo hi cell.right clock
          have ht' := ownerNoDue_temporal D cert hmst I m cell hcell hcanonical eligible clock st ht lo hi hunreg hright
          have hphase' : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right
              (.unreg lo hi :: doneRev) rest eligible clock' := by
            apply OwnerCursorPhases.keep_head D cert hmst I cell.family cell.left cell.right doneRev rest
              (.unreg lo hi) eligible clock clock' hphase
            · intro a ha
              exact (ownerFamilyCovered_head_disjoint D cert hmst I cell.family doneRev.reverse rest
                (.unreg lo hi) a hp.ordered ha).2
            · intro a ha
              rw [ownerFamilyCovered_unreg] at ha
              simp only [clock',ownerAdvanceRunClock,if_pos ha]
            · intro a ha
              rw [ownerFamilyCovered_unreg] at ha
              simp only [clock',ownerAdvanceRunClock,if_neg ha]
          have houtside' : ∀ a, I.familyOf a ≠ cell.family → clock' a = initialClock a ∧ (eligible a ↔ initialEligible a) := by
            intro a ha
            have hn : ¬ (I.familyOf a = cell.family ∧ lo ≤ (I.familyPos a).val ∧ (I.familyPos a).val ≤ hi) := fun h => ha h.1
            simpa only [clock',ownerAdvanceRunClock,if_neg hn] using houtside a ha
          have hout := ih (.unreg lo hi :: doneRev) rest st cuts eligible clock' ht' hphase' hs
            (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hp)
            (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hb) hworkrest houtside' hadvance
            ((.unreg lo hi,upper)::doneRow) restRow
            (by simpa only [List.map_cons] using congrArg (List.cons (.unreg lo hi)) hDoneMap)
            hRestMap (OwnerLeaseRowsValid.cons D cert hmst I hLeaseHead hDoneValid) hLeaseRest
          have hpays := ownerRunLease_failed_query_pays D cert hmst I st cell.family lo hi upper cell.left cell.right
            (cuts cell.family) sfm (hs.vc _) (hs.valid _ sfm hslot) hrun hlo hLeaseHead hkeys
            (I.activation_width m cell hcell) hdue
          dsimp only [key] at hdue
          simp only [ownerScanFamily,ownerScanFamily_history,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue]
          apply ownerLeaseCountResult_lift D cert hmst I cell _
            [.query cell.family lo hi cell.left cell.right (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key] _ _ _ hout
          simp only [ownerHistoryWork,ownerHistoryRegistrationWeight,ownerLeaseRowPotential_cons,ownerLeaseRowPotential_nil,ownerLeaseRowPotential_append,
            List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,zero_add]
          linarith
        | some z =>
          have hquery := ownerFamily_due_query D cert hmst I cell.family cell.left cell.right lo hi hlo st
            (cuts cell.family) sfm (hs.valid _ sfm hslot) (hs.vc _) hrun z hdue
          have hidx : lo ≤ key.idx.val ∧ key.idx.val ≤ hi := ⟨hquery.1,hquery.2.1⟩
          let reg := (ownerRegisterAtom D cert hmst I cell.family cell.right z lo hi key.idx st).val
          let cuts1 := Function.update cuts cell.family (familySplitCuts (cuts cell.family) lo hi key.idx.val)
          have ht' : OwnerTemporalInvariant D cert hmst I m eligible clock reg.2 :=
            ownerRegisterAtom_temporal D cert hmst I eligible clock m cell.family cell.right z lo hi key.idx st ht
              (ownerClockProvenance_family_right D cert hmst I hc m clock ht.provenance cell hcell)
              (hunreg key.idx hidx.1 hidx.2) hquery.2.2.1
              (by rw [(hphase.todo _ (hcovered key.idx hidx.1 hidx.2)).2]; exact hquery.2.2.2.1)
          have hs1 := ownerRegisterAtom_familySFMInv D cert hmst I cell.family cell.right z lo hi key.idx st cuts hs
            sfm hslot hrun hidx.1 hidx.2
          have hp1 : FamilyPiecesValid (cuts1 cell.family) (doneRev.reverse ++ reg.1 ++ rest) := by
            rw [ownerRegisterAtom_pieces]
            simpa only [cuts1,Function.update_self] using hp.split_run key.idx hidx.1 hidx.2
          have hb1 : OwnerFamilyRegistration D cert hmst I reg.2 cell.family (doneRev.reverse ++ reg.1 ++ rest) := by
            rw [ownerRegisterAtom_pieces]
            exact OwnerFamilyRegistration.of_registered_eq D cert hmst
              (ownerFamilyRegistration_split_run D cert hmst I st cell.family (cuts cell.family) doneRev.reverse rest
                lo hi key.idx hidx.1 hidx.2 hp hb)
              (ownerRegisterAtom_registered D cert hmst I cell.family cell.right z lo hi key.idx st)
          have hphase1 : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right doneRev (reg.1 ++ rest) eligible clock := by
            rw [ownerRegisterAtom_pieces]
            exact OwnerCursorPhases.split D cert hmst I cell.family cell.left cell.right doneRev rest lo hi key.idx eligible clock hphase hidx.1 hidx.2
          have hwork1 : familyCursorWork (reg.1 ++ rest) ≤ fuel := by
            rw [ownerRegisterAtom_pieces,familyCursorWork_append]
            have hw := familySplitPieces_work lo hi key.idx hidx.1 hidx.2
            rw [familyCursorWork_cons] at hf
            omega
          let birthRow := ownerRegistrationLeaseRow D cert hmst I cell.family cell.right z lo hi key.idx
          have hBirthMap : birthRow.map Prod.fst = reg.1 := by
            rw [ownerRegisterAtom_pieces]
            exact ownerRegistrationLeaseRow_pieces D cert hmst I _ _ _ _ _ _
          have hDoneValid' := ownerRegisterAtom_leaseRows_valid D cert hmst I cell.family cell.right z lo hi key.idx st
            cell.family doneRow hDoneValid (hunreg key.idx hidx.1 hidx.2)
          have hRestValid' := ownerRegisterAtom_leaseRows_valid D cert hmst I cell.family cell.right z lo hi key.idx st
            cell.family restRow hLeaseRest (hunreg key.idx hidx.1 hidx.2)
          have hBirthValid := ownerRegistrationLeaseRow_valid D cert hmst I cell.family cell.right z lo hi key.idx st
            ht.numeric.storage ht.numeric.structural ht.numeric.unopened hidx.1 hidx.2 hbounds.2 hunreg
          have hout := ih doneRev (reg.1 ++ rest) reg.2 cuts1 eligible clock ht' hphase1 hs1
            (by simpa only [List.append_assoc] using hp1)
            (by simpa only [List.append_assoc] using hb1) hwork1 houtside
            (OwnerStateAdvance.trans D cert hmst I hadvance
              (ownerStateDecrease_advance D cert hmst I (ownerRegisterAtom_stateDecrease D cert hmst I cell.family cell.right z lo hi key.idx st)))
            doneRow (birthRow++restRow) hDoneMap (by rw [List.map_append,hBirthMap,hRestMap])
            hDoneValid' (OwnerLeaseRowsValid.append D cert hmst I hBirthValid hRestValid')
          have hBirthPot : ownerLeaseRowPotential (I.width cell.family) cell.left birthRow ≤
              ownerLeaseBirthWeight D cert hmst I (I.familyOrder cell.family key.idx) :=
            ownerRegistrationLeaseRow_potential D cert hmst I cell.family cell.left cell.right z lo hi key.idx
              (I.activation_width m cell hcell) hquery.2.2.2.2.le
          have hOld := ownerCalendarLease_one_le (I.width cell.family) cell.left upper
          dsimp only [key] at hdue hidx
          simp only [ownerScanFamily,ownerScanFamily_history,hlo,↓reduceDIte,hslot,Comp.bind_val',hdue,hidx,true_and,↓reduceIte]
          apply ownerLeaseCountResult_lift D cert hmst I cell _
            [.query cell.family lo hi cell.left cell.right (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.key,
              .registration cell.family lo hi (splitFindminSFM.findMin sfm ⟨lo,hlo⟩).val.idx z cell.right] _ _ _ hout
          simp only [ownerHistoryWork,ownerHistoryRegistrationWeight,ownerLeaseRowPotential_cons,
            ownerLeaseRowPotential_nil,ownerLeaseRowPotential_append,List.map_cons,List.map_nil,List.sum_cons,
            List.sum_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,zero_add]
          dsimp only [key] at hBirthPot
          linarith
      | reg pos =>
        let a := I.familyOrder cell.family pos
        let out := (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val
        let clock' := Function.update clock a (if (cell.right : WithTop ℝ) ≤ st.deadline a then cell.right else 0)
        have hcov : OwnerFamilyCovered D cert hmst I cell.family (.reg pos :: rest) a :=
          ⟨pos,rfl,.reg pos,List.mem_cons_self ..,le_refl _,le_refl _⟩
        have hreg : st.registered a = true := hb (.reg pos) (List.mem_append_right _ (List.mem_cons_self ..))
        have htemporal := ownerVisitAtomCell_temporal D cert hmst I hc m cell hcell eligible clock st ht a
          (I.familyOf_order _ _) (hphase.todo a hcov).1 (hphase.todo a hcov).2 hreg
        have hslotready := ht.numeric.storage.local_present a
        obtain ⟨s,hslot⟩ := hslotready
        have hready : OwnerCellReady D cert hmst I a cell.left (st.deadline a) s := by
          rw [← (hphase.todo a hcov).2]
          exact ht.ready a (hphase.todo a hcov).1 s hslot
        have hw : cell.right = cell.left + I.width (I.familyOf a) := by
          rw [I.familyOf_order]; exact I.activation_width m cell hcell
        have hgg := ownerVisitAtomCell_globalGraph D cert hmst I st m cell hcanonical ht.numeric.storage ht.graph
          a (I.familyOf_order _ _) s hslot hready
          (by rw [← (hphase.todo a hcov).2]; exact ht.frontiers a s hslot) (ht.cap a hreg) hw
        have hadvance' := OwnerStateAdvance.trans D cert hmst I hadvance
          (ownerVisitAtomCell_stateAdvance D cert hmst I a cell.left cell.right hw st s hslot hready)
        have hs1 := ownerVisitAtomCell_familySFMInv D cert hmst I a cell.left cell.right st cuts hs
        have hb1 : OwnerFamilyRegistration D cert hmst I out cell.family (doneRev.reverse ++ .reg pos :: rest) :=
          OwnerFamilyRegistration.of_registered_eq D cert hmst hb
            (ownerVisitAtomCell_registered D cert hmst I a cell.left cell.right st)
        have hdeadline : out.deadline = st.deadline := ownerVisitAtomCell_deadline D cert hmst I a cell.left cell.right st
        obtain ⟨after,hafter⟩ := htemporal.numeric.storage.local_present a
        have hdisj : ∀ b, OwnerFamilyCovered D cert hmst I cell.family [.reg pos] b →
            ¬ OwnerFamilyCovered D cert hmst I cell.family rest b := by
          intro b h
          exact (ownerFamilyCovered_head_disjoint D cert hmst I cell.family doneRev.reverse rest
            (.reg pos) b hp.ordered h).2
        have hother : ∀ b, ¬ OwnerFamilyCovered D cert hmst I cell.family [.reg pos] b → clock' b = clock b := by
          intro b h
          have hne : b ≠ a := by simpa only [ownerFamilyCovered_reg] using h
          exact Function.update_of_ne hne _ _
        by_cases hdrop : after.status (I.localRoot a) = .retired ∨ ¬ (cell.right : WithTop ℝ) ≤ out.deadline a
        · have hcomplete : OwnerAtomComplete D cert hmst I out a := by
            rcases hdrop with hret | hcap
            · apply ownerAtomComplete_retired D cert hmst I out a htemporal.graph.lifecycle
              intro t ht
              have heq : t = after := Option.some.inj (ht.symm.trans hafter)
              subst t
              exact hret
            · apply ownerAtomComplete_after_deadline D cert hmst I out a cell.right hgg.2
              · intro x
                rw [hdeadline]
                exact ht.cap a hreg x
              · exact lt_of_not_ge hcap
          let eligible' := fun b => eligible b ∧ ¬ OwnerFamilyCovered D cert hmst I cell.family [.reg pos] b
          have ht' : OwnerTemporalInvariant D cert hmst I m eligible' clock' out := by
            apply ownerTemporal_restrict D cert hmst I m _ eligible' clock' out htemporal
            · intro b hb
              exact ⟨hb.1,Or.inl (by simpa only [ownerFamilyCovered_reg] using hb.2)⟩
            · intro b hb hn
              have hba : b = a := by
                by_contra hne
                exact hn ⟨hb.1,(by simpa only [ownerFamilyCovered_reg] using hne)⟩
              subst b
              exact hcomplete
          have hphase' := OwnerCursorPhases.drop_head D cert hmst I cell.family cell.left cell.right doneRev rest
            (.reg pos) eligible clock clock' hphase hdisj hother (by
              intro b hb hhead
              exact (ownerFamilyCovered_head_disjoint D cert hmst I cell.family doneRev.reverse rest
                (.reg pos) b hp.ordered hhead).1 hb)
          have hsub : (doneRev.reverse ++ rest).Sublist (doneRev.reverse ++ .reg pos :: rest) :=
            (List.Sublist.cons (.reg pos) (List.Sublist.refl rest)).append_left _
          have houtside' : ∀ b, I.familyOf b ≠ cell.family → clock' b = initialClock b ∧ (eligible' b ↔ initialEligible b) := by
            intro b hb
            have hn : ¬ OwnerFamilyCovered D cert hmst I cell.family [.reg pos] b :=
              fun h => hb (ownerFamilyCovered_family D cert hmst I cell.family [.reg pos] b h)
            exact ⟨(hother b hn).trans (houtside b hb).1,by
              simpa only [eligible',not_false_eq_true,hn,and_true] using (houtside b hb).2⟩
          have hDoneValid' := ownerVisitAtomCell_leaseRows_valid D cert hmst I a cell.left cell.right st
            cell.family doneRow hDoneValid
          have hRestValid' := ownerVisitAtomCell_leaseRows_valid D cert hmst I a cell.left cell.right st
            cell.family restRow hLeaseRest
          have hout := ih doneRev rest out cuts eligible' clock' ht' hphase' hs1 (hp.sublist hsub)
            (OwnerFamilyRegistration.sublist D cert hmst hb1 hsub) hworkrest houtside' hadvance'
            doneRow restRow hDoneMap hRestMap hDoneValid' hRestValid'
          have hOld := ownerCalendarLease_one_le (I.width cell.family) cell.left upper
          rw [ownerScanFamily_reg_val D cert hmst I cell.family cell.left cell.right fuel doneRev rest pos st out rfl after hafter]
          dsimp only [a] at hdrop
          simp only [if_pos hdrop,ownerScanFamily_history]
          apply ownerLeaseCountResult_lift D cert hmst I cell _
            [.visit (I.familyOrder cell.family pos) cell.left cell.right] _ _ _ hout
          simp only [ownerHistoryWork,ownerHistoryRegistrationWeight,ownerLeaseRowPotential_cons,
            Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,zero_add]
          linarith
        · have hcap : (cell.right : WithTop ℝ) ≤ st.deadline a := by
            rw [← hdeadline]
            exact not_not.mp (fun hn => hdrop (Or.inr hn))
          have ht' : OwnerTemporalInvariant D cert hmst I m eligible clock' out := by
            simpa only [clock',out,hcap,↓reduceIte,or_true,and_true] using htemporal
          have hphase' := OwnerCursorPhases.keep_head D cert hmst I cell.family cell.left cell.right doneRev rest
            (.reg pos) eligible clock clock' hphase hdisj (by
              intro b hb
              have hba : b = a := (ownerFamilyCovered_reg D cert hmst I cell.family pos b).mp hb
              subst b
              simp only [clock',Function.update_self,if_pos hcap]) hother
          have houtside' : ∀ b, I.familyOf b ≠ cell.family → clock' b = initialClock b ∧ (eligible b ↔ initialEligible b) := by
            intro b hb
            have hn : ¬ OwnerFamilyCovered D cert hmst I cell.family [.reg pos] b :=
              fun h => hb (ownerFamilyCovered_family D cert hmst I cell.family [.reg pos] b h)
            exact ⟨(hother b hn).trans (houtside b hb).1,(houtside b hb).2⟩
          have hDoneValid' := ownerVisitAtomCell_leaseRows_valid D cert hmst I a cell.left cell.right st
            cell.family ((.reg pos,upper)::doneRow) (OwnerLeaseRowsValid.cons D cert hmst I hLeaseHead hDoneValid)
          have hRestValid' := ownerVisitAtomCell_leaseRows_valid D cert hmst I a cell.left cell.right st
            cell.family restRow hLeaseRest
          have hout := ih (.reg pos :: doneRev) rest out cuts eligible clock' ht' hphase' hs1
            (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hp)
            (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hb1) hworkrest houtside' hadvance'
            ((.reg pos,upper)::doneRow) restRow (by simpa only [List.map_cons] using congrArg (List.cons (.reg pos)) hDoneMap)
            hRestMap hDoneValid' hRestValid'
          have hU : cell.right ≤ upper := by
            have hh := hcap
            rw [hLeaseHead.2] at hh
            exact WithTop.coe_le_coe.mp hh
          have hPays := ownerCalendarLease_advance (I.width cell.family) cell.left cell.right upper
            (I.width_pos _) (I.activation_width m cell hcell) hU
          rw [ownerScanFamily_reg_val D cert hmst I cell.family cell.left cell.right fuel doneRev rest pos st out rfl after hafter]
          dsimp only [a] at hdrop
          simp only [if_neg hdrop,ownerScanFamily_history]
          apply ownerLeaseCountResult_lift D cert hmst I cell _
            [.visit (I.familyOrder cell.family pos) cell.left cell.right] _ _ _ hout
          simp only [ownerHistoryWork,ownerHistoryRegistrationWeight,ownerLeaseRowPotential_cons,
            Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,zero_add]
          linarith

end SSSP.Auxiliary
