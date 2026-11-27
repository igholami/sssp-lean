import SSSP.Auxiliary.OwnerCellSemantics
import SSSP.Evaluation.LoggedCost
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Actual logged clipped visitation pays from twice the evaluator's potential.
The extra constant is per cell call, not per internal local slot. -/
theorem ownerCell_local_amortized_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (cap : WithTop ℝ)
    (hwidth : hi = lo + I.width (I.familyOf a))
    (cuts : Finset ℕ) (st : OwnerLocalState D cert hmst I a)
    (ghost : GhostState (I.bundle a).onh)
    (hs : StructInv (I.bundle a).onh cuts st (fun _ => False))
    (hg : GhostInv (I.bundle a).onh st ghost (fun _ => False))
    (hclean : CleanBefore st (I.localRoot a) lo)
    (hclip : ∀ w cPt, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      ghost.clipPt w = some cPt → cPt ≤ lo)
    (hlive : ∀ sl ex ps, st.status (I.localRoot a) = .live sl ex ps →
      (ghost.clipPt (I.localRoot a)).getD sl = lo ∧ (lo : WithTop ℝ) ≤ cap) :
    let call := visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi cap none (st, [])
    ∃ cuts' ghost', StructInv (I.bundle a).onh cuts' call.val.1 (fun _ => False) ∧
      GhostInv (I.bundle a).onh call.val.1 ghost' (fun _ => False) ∧
      (call.cost : ℝ) + 2 * evalPot (I.bundle a).onh call.val.1 ghost' (fun _ => False) ≤
        2 * evalPot (I.bundle a).onh st ghost (fun _ => False) + 10030 := by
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
  have hp := (visitNode_struct_cost (I.evalAux a) env
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi cap none cuts st ghost (fun _ => False) (le_refl _) hlt hs hg (fun h => h)
    (fun A ha hn => False.elim (root_no_strict_anc _ (I.localRoot_mem a) A ha hn))
    (fun A ha hn => False.elim (root_no_strict_anc _ (I.localRoot_mem a) A ha hn))
    (fun _ _ _ h => h)
    (fun w cp hw hc l h heq => by cases Option.some.inj heq; exact hclip w cp hw hc)
    hclean hw (fun sl ex ps h => ⟨trivial, (hlive sl ex ps h).1, (hlive sl ex ps h).2⟩)
    (fun h => hs.root_unopened_exact _ (I.localRoot_mem a) h)).ex
  obtain ⟨cuts',ghost',hs',hg',hrest⟩ := hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc⟩ := hrest
  have hlogged := visitNodeLogged_cost_le (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi cap none st []
  have hloggedR : ((visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi cap none (st, [])).cost : ℝ) ≤
      2 * ((visitNode (I.evalAux a)
        ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
        (I.localRoot a) lo hi cap none st).cost : ℝ) := by exact_mod_cast hlogged
  simp only [visitNodeLogged_projection]
  refine ⟨cuts',ghost',hs',hg',?_⟩
  linarith
theorem ownerCell_local_semantics_amortized (I : OwnerSchedulerIndex D cert hmst)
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
        (ghost'.clipPt (I.localRoot a)).getD sl = hi ∧ (hi : WithTop ℝ) ≤ cap) ∧
      ((visitNodeLogged (I.evalAux a)
        ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
        (I.localRoot a) lo hi cap none (st, [])).cost : ℝ) +
        2 * evalPot (I.bundle a).onh res.1 ghost' (fun _ => False) ≤
        2 * evalPot (I.bundle a).onh st ghost (fun _ => False) + 10030 := by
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
  obtain ⟨cuts',ghost',hf',hs',hg',_,_,_,hclip',_,_,_,_,_,_,_,hclean',hlive',hcost⟩ := hp
  simp only [visitNodeLogged_projection]
  refine ⟨cuts',ghost',hf',hs',hg',hclean',?_,?_,?_⟩
  · intro w cp hw hc
    rcases hclip' w cp hw hc lo hi rfl with h | ⟨_,h⟩
    · linarith
    · exact le_of_eq h
  · intro sl ex ps h
    exact ⟨(hlive' sl ex ps h).2.2.2.2.1, (hlive' sl ex ps h).2.1⟩

  · have hlog := visitNodeLogged_cost_le (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi cap none st []
    have hlogR : ((visitNodeLogged (I.evalAux a)
        ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
        (I.localRoot a) lo hi cap none (st, [])).cost : ℝ) ≤
        2 * ((visitNode (I.evalAux a)
          ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
          (I.localRoot a) lo hi cap none st).cost : ℝ) := by exact_mod_cast hlog
    linarith

end SSSP.Auxiliary
