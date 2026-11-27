import SSSP.Auxiliary.OwnerCellReady
import SSSP.Auxiliary.OwnerExternalRelaxation
import SSSP.Auxiliary.OwnerBaseOffers
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Existing permanent emissions survive, while tentative labels decrease;
new permanent emissions may be added by an actual local visit. -/
def OwnerStateAdvance (I : OwnerSchedulerIndex D cert hmst)
    (before after : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a s, before.localState a = some s → ∃ s', after.localState a = some s' ∧
    (∀ x (d : ℝ), s.emitted x = (d : WithTop ℝ) → s'.emitted x = (d : WithTop ℝ)) ∧
    ∀ x, s'.tent x ≤ s.tent x

theorem ownerStateDecrease_advance (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (h : OwnerStateDecrease D cert hmst I st st') :
    OwnerStateAdvance D cert hmst I st st' := by
  intro a s hs
  obtain ⟨s',hs',he,ht⟩ := h a s hs
  exact ⟨s',hs',fun x d hd => by simpa only [he] using hd,ht⟩

theorem OwnerStateAdvance.trans (I : OwnerSchedulerIndex D cert hmst)
    {s t u : OwnerSchedulerState D cert hmst I}
    (hst : OwnerStateAdvance D cert hmst I s t) (htu : OwnerStateAdvance D cert hmst I t u) :
    OwnerStateAdvance D cert hmst I s u := by
  intro a old ho
  obtain ⟨mid,hm,he,ht⟩ := hst a old ho
  obtain ⟨new,hn,he',ht'⟩ := htu a mid hm
  exact ⟨new,hn,fun x d hd => he' x d (he x d hd),fun x => (ht' x).trans (ht x)⟩

theorem ownerOfferPosted_advance (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (h : OwnerStateAdvance D cert hmst I st st')
    {v : Fin (auxGraph D cert).n} {value : ℝ} (hp : OwnerOfferPosted D cert hmst I st v value) :
    OwnerOfferPosted D cert hmst I st' v value := by
  intro hv
  obtain ⟨s,hs,hp⟩ := hp hv
  obtain ⟨s',hs',he,ht⟩ := h _ s hs
  refine ⟨s',hs',?_⟩
  rcases hp with hp | hp
  · left
    cases hval : s.emitted (I.native v hv) with
    | top => exact False.elim (hp hval)
    | coe d => rw [he _ d hval]; exact WithTop.coe_ne_top
  · exact Or.inr ((ht _).trans hp)

theorem ownerBaseOffersPosted_advance (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (h : OwnerStateAdvance D cert hmst I st st')
    (hb : OwnerBaseOffersPosted D cert hmst I st) : OwnerBaseOffersPosted D cert hmst I st' :=
  ⟨fun v => ownerOfferPosted_advance D cert hmst I h (hb.1 v),
    fun e he => ownerOfferPosted_advance D cert hmst I h (hb.2 e he)⟩

theorem ownerCell_label_advance (I : OwnerSchedulerIndex D cert hmst)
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
      (I.localRoot a) lo hi cap none (st, [])).val.1
    (∀ x, res.tent x ≤ st.tent x) ∧
      (∀ x (d : ℝ), st.emitted x = (d : WithTop ℝ) → res.emitted x = (d : WithTop ℝ)) := by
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
  obtain ⟨cuts',ghost',hf',hs',hg',_,_,_,_,_,htent,hemit,_⟩ := hp
  simp only [visitNodeLogged_projection]
  exact ⟨htent,hemit⟩

/-- The actual persistent local visit and its outside-exit posting preserve old
permanent emissions and monotonically improve all loaded tentative arrays. -/
theorem ownerVisitAtomCell_stateAdvance (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (lo hi : ℝ) (hw : hi = lo + I.width (I.familyOf a))
    (st : OwnerSchedulerState D cert hmst I)
    (localSt : OwnerLocalState D cert hmst I a) (hslot : st.localState a = some localSt)
    (hr : OwnerCellReady D cert hmst I a lo (st.deadline a) localSt) :
    OwnerStateAdvance D cert hmst I st (ownerVisitAtomCell D cert hmst I a lo hi st).val := by
  obtain ⟨cuts,ghost,hs,hg,hf,hclean,hclip,hlive⟩ := hr
  have hl := ownerCell_label_advance D cert hmst I a lo hi (st.deadline a) hw
    cuts localSt ghost hs hg hf hclean hclip hlive
  let res := (visitNodeLogged (I.evalAux a)
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) lo hi (st.deadline a) none (localSt,[])).val
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with localState := Function.update st.localState a (some res.1)}
  have hstep : OwnerStateAdvance D cert hmst I st st1 := by
    intro b old hold
    by_cases hb : b = a
    · subst b
      have heq : old = localSt := Option.some.inj (hold.symm.trans hslot)
      subst old
      exact ⟨res.1,Function.update_self _ _ _,hl.2,hl.1⟩
    · exact ⟨old,(Function.update_of_ne hb _ _).trans hold,fun _ _ h => h,fun _ => le_refl _⟩
  have hpost := ownerStateDecrease_advance D cert hmst I
    (ownerProcessEmissionLog_stateDecrease D cert hmst I a res.2 st1)
  have hout := OwnerStateAdvance.trans D cert hmst I hstep hpost
  simpa only [ownerVisitAtomCell,Comp.bind_val',Comp.emit_val,hslot] using hout

end SSSP.Auxiliary
