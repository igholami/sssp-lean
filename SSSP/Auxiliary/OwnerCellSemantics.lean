import SSSP.Auxiliary.OwnerSchedulerStructural
import SSSP.Auxiliary.OwnerSchedulerFeasibility
import SSSP.Evaluation.LoggedFeasibility
import SSSP.Auxiliary.OwnerLocalFeasibility
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The actual logged cell call preserves the full local evaluator master
invariants. Its window is the current family cell and its permanent cap is the
lasting registration deadline supplied by the scheduler. -/
theorem ownerCell_local_semantics (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (cap : WithTop ℝ)
    (hwidth : hi = lo + I.width (I.familyOf a))
    (cuts : Finset ℕ) (st : OwnerLocalState D cert hmst I a)
    (ghost : GhostState (I.bundle a).onh)
    (hs : StructInv (I.bundle a).onh cuts st (fun _ => False))
    (hg : GhostInv (I.bundle a).onh st ghost (fun _ => False))
    (hf : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] st)
    (hclean : CleanBefore st (I.localRoot a) lo)
    (hclip : ∀ w cPt, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      ghost.clipPt w = some cPt → cPt ≤ lo)
    (hlive : ∀ sl ex ps, st.status (I.localRoot a) = .live sl ex ps →
      (ghost.clipPt (I.localRoot a)).getD sl = lo ∧ (lo : WithTop ℝ) ≤ cap) :
    let res := (visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi cap none (st, [])).val
    ∃ cuts' ghost',
      FeasInv (I.bundle a).onh [(auxRoot D cert,0)] res.1 ∧
      StructInv (I.bundle a).onh cuts' res.1 (fun _ => False) ∧
      GhostInv (I.bundle a).onh res.1 ghost' (fun _ => False) ∧
      (∀ x, ActiveUnder res.1 (I.localRoot a) x →
        (hi : WithTop ℝ) ≤ res.1.tent x ∨ cap < res.1.tent x) ∧
      (∀ w cPt, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
        ghost'.clipPt w = some cPt → cPt ≤ hi) ∧
      (∀ sl ex ps, res.1.status (I.localRoot a) = .live sl ex ps →
        (ghost'.clipPt (I.localRoot a)).getD sl = hi ∧ (hi : WithTop ℝ) ≤ cap) := by
  have hlt : lo < hi := by rw [hwidth]; linarith [I.width_pos (I.familyOf a)]
  let env : ClipEnv (I.bundle a).onh :=
    { cell := some (lo,hi)
      nu_le_cell := fun l h heq C hC => by
        cases Option.some.inj heq
        have hn := I.localUnits_le a C hC
        linarith }
  have hw : ValidWindow env hi cap none :=
    ⟨Or.inr (Or.inr ⟨lo,rfl⟩), fun l h heq => by cases Option.some.inj heq; exact le_refl _,
      fun _ h => by cases h⟩
  have hp := (visitNode_struct_cost_feas [(auxRoot D cert,0)] (I.evalAux a) env
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi cap none cuts st ghost (fun _ => False) (le_refl _) hlt hs hg (fun h => h)
    (fun A ha hn => False.elim (root_no_strict_anc _ (I.localRoot_mem a) A ha hn))
    (fun A ha hn => False.elim (root_no_strict_anc _ (I.localRoot_mem a) A ha hn))
    (fun _ _ _ h => h)
    (fun w cp hw hc l h heq => by cases Option.some.inj heq; exact hclip w cp hw hc)
    hclean hw (fun sl ex ps h => ⟨trivial, (hlive sl ex ps h).1, (hlive sl ex ps h).2⟩)
    (fun h => hs.root_unopened_exact _ (I.localRoot_mem a) h) hf).ex
  obtain ⟨cuts',ghost',hf',hs',hg',_,_,_,hclip',_,_,_,_,_,_,_,hclean',hlive',_⟩ := hp
  simp only [visitNodeLogged_projection]
  refine ⟨cuts',ghost',hf',hs',hg',hclean',?_,?_⟩
  · intro w cp hw hc
    rcases hclip' w cp hw hc lo hi rfl with h | ⟨_,h⟩
    · linarith
    · exact le_of_eq h
  · intro sl ex ps h
    exact ⟨(hlive' sl ex ps h).2.2.2.2.1, (hlive' sl ex ps h).2.1⟩

/-- The actual scheduler cell call, including its incremental retained-exit
scan and pending-key posts, preserves physical label and local representation
soundness when entered at its certified current clipping frontier. -/
theorem ownerVisitAtomCell_sound (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hwidth : hi = lo + I.width (I.familyOf a))
    (stG : OwnerSchedulerState D cert hmst I)
    (hglobal : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] stG)
    (hstructural : OwnerLocalStructural D cert hmst I stG)
    (localSt : OwnerLocalState D cert hmst I a) (hslot : stG.localState a = some localSt)
    (cuts : Finset ℕ) (ghost : GhostState (I.bundle a).onh)
    (hs : StructInv (I.bundle a).onh cuts localSt (fun _ => False))
    (hg : GhostInv (I.bundle a).onh localSt ghost (fun _ => False))
    (hf : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] localSt)
    (hclean : CleanBefore localSt (I.localRoot a) lo)
    (hclip : ∀ w cp, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      ghost.clipPt w = some cp → cp ≤ lo)
    (hlive : ∀ sl ex ps, localSt.status (I.localRoot a) = .live sl ex ps →
      (ghost.clipPt (I.localRoot a)).getD sl = lo ∧ (lo : WithTop ℝ) ≤ stG.deadline a) :
    OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)]
      (ownerVisitAtomCell D cert hmst I a lo hi stG).val ∧
    OwnerLocalStructural D cert hmst I
      (ownerVisitAtomCell D cert hmst I a lo hi stG).val := by
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (stG.deadline a) none (localSt, [])).val
  obtain ⟨cuts',ghost',hf',hs',hg',_⟩ := ownerCell_local_semantics D cert hmst I a lo hi
    (stG.deadline a) hwidth cuts localSt ghost hs hg hf hclean hclip hlive
  let st1 : OwnerSchedulerState D cert hmst I :=
    {stG with localState := Function.update stG.localState a (some res.1)}
  have hlabels1 : OwnerLabelsFeasible D cert hmst I [(auxRoot D cert,0)] st1 :=
    ownerLabelsFeasible_local_update D cert hmst I _ stG hglobal a res.1
      ⟨hf'.tent_feas,hf'.emit_feas⟩
  have hstruct1 : OwnerLocalStructural D cert hmst I st1 :=
    ownerLocalStructural_local_update D cert hmst I stG hstructural a res.1
      ⟨cuts',ghost',hs',hg'⟩
  have htrace := visitNodeLogged_traceInv (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (stG.deadline a) none localSt [] (structInv_emissionTraceInv_nil hs)
  have hevents := emissionTraceInv_events_feasible hf' htrace
  have hout := ownerProcessEmissionLog_labelsFeasible D cert hmst I [(auxRoot D cert,0)]
    a res.2 st1 hlabels1 hevents
  have hsout := ownerProcessEmissionLog_localStructural D cert hmst I a res.2 st1 hstruct1
  simpa only [ownerVisitAtomCell, Comp.bind_val', Comp.emit_val, hslot] using And.intro hout hsout

/-- Registration's lasting diameter deadline bounds every physical vertex
represented by the local atom hierarchy. -/
theorem ownerRegistration_cap_sound (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (x : Fin (I.bundle a).cap.D.N) (z : ℝ)
    (hz : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ (z : WithTop ℝ)) :
    ∀ y : Fin (I.bundle a).cap.D.N,
      targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
        ((I.bundle a).cap.D.proj y) ≤ ((z + I.diameter a : ℝ) : WithTop ℝ) := by
  intro y
  rw [ownerRoot_targetDist D cert] at hz ⊢
  have h := J_aux_le_add_atomTreeWeight D cert
    (ownerIndex_local_proj_mem D cert hmst I a x) (ownerIndex_local_proj_mem D cert hmst I a y)
  rw [I.diameter_eq]
  exact WithTop.coe_le_coe.mpr (by linarith [WithTop.coe_le_coe.mp hz])

theorem ownerVisitAtomCell_fullSound (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hwidth : hi = lo + I.width (I.familyOf a))
    (stG : OwnerSchedulerState D cert hmst I)
    (hglobal : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] stG)
    (hstructural : OwnerLocalStructural D cert hmst I stG)
    (localSt : OwnerLocalState D cert hmst I a) (hslot : stG.localState a = some localSt)
    (cuts : Finset ℕ) (ghost : GhostState (I.bundle a).onh)
    (hs : StructInv (I.bundle a).onh cuts localSt (fun _ => False))
    (hg : GhostInv (I.bundle a).onh localSt ghost (fun _ => False))
    (hf : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] localSt)
    (hclean : CleanBefore localSt (I.localRoot a) lo)
    (hclip : ∀ w cp, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      ghost.clipPt w = some cp → cp ≤ lo)
    (hlive : ∀ sl ex ps, localSt.status (I.localRoot a) = .live sl ex ps →
      (ghost.clipPt (I.localRoot a)).getD sl = lo ∧ (lo : WithTop ℝ) ≤ stG.deadline a) :
    OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)]
      (ownerVisitAtomCell D cert hmst I a lo hi stG).val ∧
    OwnerLocalStructural D cert hmst I
      (ownerVisitAtomCell D cert hmst I a lo hi stG).val := by
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (stG.deadline a) none (localSt, [])).val
  obtain ⟨cuts',ghost',hf',hs',hg',_⟩ := ownerCell_local_semantics D cert hmst I a lo hi
    (stG.deadline a) hwidth cuts localSt ghost hs hg hf hclean hclip hlive
  let st1 : OwnerSchedulerState D cert hmst I :=
    {stG with localState := Function.update stG.localState a (some res.1)}
  have hlabels1 : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st1 :=
    ownerLocalFeasible_local_update D cert hmst I _ stG hglobal a res.1
      hf'
  have hstruct1 : OwnerLocalStructural D cert hmst I st1 :=
    ownerLocalStructural_local_update D cert hmst I stG hstructural a res.1
      ⟨cuts',ghost',hs',hg'⟩
  have htrace := visitNodeLogged_traceInv (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (stG.deadline a) none localSt [] (structInv_emissionTraceInv_nil hs)
  have hevents := emissionTraceInv_events_feasible hf' htrace
  have hout := ownerProcessEmissionLog_localFeasible D cert hmst I [(auxRoot D cert,0)]
    a res.2 st1 hlabels1 hstruct1 hevents
  have hsout := ownerProcessEmissionLog_localStructural D cert hmst I a res.2 st1 hstruct1
  simpa only [ownerVisitAtomCell, Comp.bind_val', Comp.emit_val, hslot] using And.intro hout hsout


end SSSP.Auxiliary
