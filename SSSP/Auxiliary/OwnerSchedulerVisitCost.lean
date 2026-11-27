import SSSP.Auxiliary.OwnerSchedulerCellCost
import SSSP.Auxiliary.OwnerSchedulerPostingCost
import SSSP.Auxiliary.OwnerSchedulerResourceUpdate
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The complete actual cell operation, including logged exits and every native
post, has a telescoping global resource bound. -/
theorem ownerVisitAtomCell_amortized_cost (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hwidth : hi = lo + I.width (I.familyOf a))
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts)
    (s : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some s)
    (hclean : CleanBefore s (I.localRoot a) lo)
    (hclip : ∀ w cp, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      (ghost a).clipPt w = some cp → cp ≤ lo)
    (hlive : ∀ sl ex ps, s.status (I.localRoot a) = .live sl ex ps →
      ((ghost a).clipPt (I.localRoot a)).getD sl = lo ∧ (lo : WithTop ℝ) ≤ st.deadline a) :
    let logged := visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) lo hi (st.deadline a) none (s, [])
    let call := ownerVisitAtomCell D cert hmst I a lo hi st
    ∃ lcuts' ghost',
      OwnerLocalCostInv D cert hmst I call.val lcuts' ghost' ∧
      OwnerFamilySFMInv D cert hmst I call.val fcuts ∧
      (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val ghost' ≤
        ownerSchedulerPotential D cert hmst I st ghost + 10032 +
        16043 * ((logged.val.2.map (fun ev => ((auxGraph D cert).adj ((I.bundle a).cap.D.proj ev.1)).length)).sum : ℕ) := by
  let logged := visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none (s, [])
  obtain ⟨newcuts,newghost,hs',hg',hcost⟩ := ownerCell_local_amortized_cost D cert hmst I a lo hi
    (st.deadline a) hwidth (lcuts a) s (ghost a) (hl a s hslot).1 (hl a s hslot).2 hclean hclip hlive
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some logged.val.1)}
  let cuts1 := Function.update lcuts a newcuts
  let ghost1 := Function.update ghost a newghost
  have hl1 : OwnerLocalCostInv D cert hmst I st1 cuts1 ghost1 :=
    ownerLocalCostInv_update D cert hmst I st lcuts ghost hl a logged.val.1 newcuts newghost hs' hg'
  have hf1 : OwnerFamilySFMInv D cert hmst I st1 fcuts := ⟨hf.vc,hf.valid⟩
  have hc1 := ownerLocalResource_update D cert hmst I st ghost a s logged.val.1 hslot newghost
    (logged.cost : ℝ) 10030 hcost
  have hc2 := ownerProcessEmissionLog_amortized_cost D cert hmst I a logged.val.2 st1 cuts1 ghost1 hl1 fcuts hf1
  have hl2 := ownerProcessEmissionLog_localCostInv D cert hmst I a logged.val.2 st1 cuts1 ghost1 hl1
  have hf2 := ownerProcessEmissionLog_familySFMInv D cert hmst I a logged.val.2 st1 fcuts hf1
  have hval : (ownerVisitAtomCell D cert hmst I a lo hi st).val =
      (ownerProcessEmissionLog D cert hmst I a logged.val.2 st1).val := by
    simp only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hslot]
    rfl
  have hcostcall : (ownerVisitAtomCell D cert hmst I a lo hi st).cost =
      1 + (logged.cost + (1 + (ownerProcessEmissionLog D cert hmst I a logged.val.2 st1).cost)) := by
    simp only [ownerVisitAtomCell,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,hslot]
    rfl
  refine ⟨cuts1,ghost1,?_,?_,?_⟩
  · rw [hval]; exact hl2
  · rw [hval]; exact hf2
  · rw [hval,hcostcall]
    dsimp only [st1,ghost1,logged] at hc1 hc2 ⊢
    push_cast at hc1 hc2 ⊢
    linarith
end SSSP.Auxiliary
