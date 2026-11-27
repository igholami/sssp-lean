import SSSP.Auxiliary.OwnerPostingLocality
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

private theorem decreaseLeaf_tent_mono {phys : Multigraph} {S : StateGraph phys}
    {H : OrderedNormalizedHierarchy S} {hn : 1 ≤ S.N} (st : EvalState H hn)
    (y : Fin S.N) (value : WithTop ℝ) : ∀ x, (decreaseLeaf y value st).val.tent x ≤ st.tent x := by
  unfold decreaseLeaf
  simp only [Comp.bind_val',Comp.emit_val]
  cases he : st.emitted y with
  | coe d => exact fun _ => le_refl _
  | top =>
    simp only [Comp.bind_val',Comp.emit_val,KeyEntry.compWithTopMin_val]
    intro x
    by_cases hx : x = y
    · subst x
      rw [Function.update_self]
      exact min_le_left _ _
    · rw [Function.update_of_ne hx]

/-- Local pending updates preserve old emissions and only decrease tentative
labels. This relation records actual persistent state-slot effects. -/
def OwnerStateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (before after : OwnerSchedulerState D cert hmst I) : Prop :=
  ∀ a s, before.localState a = some s → ∃ s', after.localState a = some s' ∧
    s'.emitted = s.emitted ∧ ∀ x, s'.tent x ≤ s.tent x

theorem OwnerStateDecrease.refl (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) : OwnerStateDecrease D cert hmst I st st :=
  fun a s hs => ⟨s,hs,rfl,fun _ => le_refl _⟩

theorem OwnerStateDecrease.trans (I : OwnerSchedulerIndex D cert hmst)
    {s t u : OwnerSchedulerState D cert hmst I}
    (hst : OwnerStateDecrease D cert hmst I s t) (htu : OwnerStateDecrease D cert hmst I t u) :
    OwnerStateDecrease D cert hmst I s u := by
  intro a before hb
  obtain ⟨mid,hm,he,ht⟩ := hst a before hb
  obtain ⟨after,ha,he',ht'⟩ := htu a mid hm
  exact ⟨after,ha,he'.trans he,fun x => (ht' x).trans (ht x)⟩

theorem ownerPostPending_stateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I) :
    OwnerStateDecrease D cert hmst I st (ownerPostPending D cert hmst I v value st).val := by
  intro a s hs
  by_cases hv : v ≠ auxRoot D cert
  · by_cases ha : a = I.atomOfVertex v hv
    · subst a
      refine ⟨(decreaseLeaf (I.native v hv) (value : WithTop ℝ) s).val,
        ownerPostPending_target_localState D cert hmst I v hv value st s hs,
        decreaseLeaf_emitted_eq _ _ _,decreaseLeaf_tent_mono _ _ _⟩
    · refine ⟨s,?_,rfl,fun _ => le_refl _⟩
      exact (ownerPostPending_other_localState D cert hmst I v value st a (fun _ => ha)).trans hs
  · have hroot : v = auxRoot D cert := not_ne_iff.mp hv
    subst v
    exact ⟨s,by simpa only [ownerPostPending_root] using hs,rfl,fun _ => le_refl _⟩

def OwnerOfferPosted (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (v : Fin (auxGraph D cert).n) (value : ℝ) : Prop :=
  ∀ hv : v ≠ auxRoot D cert, ∃ s, st.localState (I.atomOfVertex v hv) = some s ∧
    (s.emitted (I.native v hv) ≠ ⊤ ∨ s.tent (I.native v hv) ≤ (value : WithTop ℝ))

theorem ownerOfferPosted_mono (I : OwnerSchedulerIndex D cert hmst)
    {st st' : OwnerSchedulerState D cert hmst I} (h : OwnerStateDecrease D cert hmst I st st')
    {v : Fin (auxGraph D cert).n} {value : ℝ} (hp : OwnerOfferPosted D cert hmst I st v value) :
    OwnerOfferPosted D cert hmst I st' v value := by
  intro hv
  obtain ⟨s,hs,hp⟩ := hp hv
  obtain ⟨s',hs',he,ht⟩ := h _ s hs
  refine ⟨s',hs',?_⟩
  rcases hp with hp | hp
  · exact Or.inl (by rwa [he])
  · exact Or.inr ((ht _).trans hp)

theorem ownerPostPending_delivered (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    OwnerOfferPosted D cert hmst I (ownerPostPending D cert hmst I v value st).val v value := by
  intro hv
  obtain ⟨s,hs⟩ := hr.local_present (I.atomOfVertex v hv)
  refine ⟨(decreaseLeaf (I.native v hv) (value : WithTop ℝ) s).val,
    ownerPostPending_target_localState D cert hmst I v hv value st s hs,?_⟩
  by_cases hem : s.emitted (I.native v hv) = ⊤
  · right
    simp only [decreaseLeaf,Comp.bind_val',Comp.emit_val,hem,KeyEntry.compWithTopMin_val,Function.update_self]
    exact min_le_right _ _
  · left
    rwa [decreaseLeaf_emitted_eq]

theorem ownerPostOfferList_stateDecrease (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I) :
    OwnerStateDecrease D cert hmst I st (ownerPostOfferList D cert hmst I offers st).val := by
  induction offers generalizing st with
  | nil => exact OwnerStateDecrease.refl D cert hmst I st
  | cons p rest ih =>
    exact (ownerPostPending_stateDecrease D cert hmst I _ _ st).trans D cert hmst I (ih _)

theorem ownerPostOfferList_delivered (I : OwnerSchedulerIndex D cert hmst)
    (offers : List (Fin (auxGraph D cert).n × ℝ)) (st : OwnerSchedulerState D cert hmst I)
    (hr : OwnerStorageReady D cert hmst I st) :
    ∀ v value, (v,value) ∈ offers →
      OwnerOfferPosted D cert hmst I (ownerPostOfferList D cert hmst I offers st).val v value := by
  induction offers generalizing st with
  | nil => intro v value hm; cases hm
  | cons p rest ih =>
    intro v value hm
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      exact ownerOfferPosted_mono D cert hmst I (ownerPostOfferList_stateDecrease D cert hmst I rest _)
        (ownerPostPending_delivered D cert hmst I v value st hr)
    · exact ih _ (ownerPostPending_storageReady D cert hmst I _ _ st hr) v value hm

end SSSP.Auxiliary
