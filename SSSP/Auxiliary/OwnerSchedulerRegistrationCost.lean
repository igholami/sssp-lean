import SSSP.Auxiliary.OwnerSchedulerPostingCost
import SSSP.Auxiliary.OwnerSchedulerResourceUpdate
import SSSP.Auxiliary.OwnerFamilySplitCost
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerBoundaryPosting (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (right z diameter gap : ℝ)
    (st : OwnerSchedulerState D cert hmst I) : Comp (OwnerSchedulerState D cert hmst I) :=
  Comp.bind (Comp.realAdd z diameter) fun d1 =>
  Comp.bind (Comp.realAdd d1 gap) fun d2 =>
  Comp.bind (Comp.realMax right d2) fun offer => ownerPostPending D cert hmst I v offer st

 theorem ownerBoundaryPosting_amortized (I : OwnerSchedulerIndex D cert hmst)
    (v : Fin (auxGraph D cert).n) (right z diameter gap : ℝ)
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts) :
    let call := ownerBoundaryPosting D cert hmst I v right z diameter gap st
    OwnerLocalCostInv D cert hmst I call.val lcuts ghost ∧
    OwnerFamilySFMInv D cert hmst I call.val fcuts ∧
    (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost + 16005 := by
  have hc := ownerPostPending_amortized_cost D cert hmst I v (max right (z+diameter+gap)) st lcuts ghost hl fcuts hf
  have hli := ownerPostPending_localCostInv D cert hmst I v (max right (z+diameter+gap)) st lcuts ghost hl
  have hfi := ownerPostPending_familySFMInv D cert hmst I v (max right (z+diameter+gap)) st fcuts hf
  simp only [ownerBoundaryPosting,Comp.bind_val',Comp.bind_cost',Comp.realAdd_val,Comp.realAdd_cost,
    Comp.realMax_val,Comp.realMax_cost,Nat.cast_add,Nat.cast_ofNat]
  exact ⟨hli,hfi,by norm_num at ⊢; linarith⟩

/-- Registering one actual due atom pays its two real splits from the family
SFM residual resource and makes at most two bounded-cost boundary postings. -/
theorem ownerRegisterAtom_amortized_cost (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (lcuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts)
    (sfm : splitFindminSFM.State (I.familySize f) (I.familySize_pos f))
    (hslot : st.familySFM f = some sfm)
    (hrun : FamilyPieceValid (fcuts f) (.unreg lo hi : EvalPiece (I.familySize f)))
    (hlo : lo ≤ pos.val) (hhi : pos.val ≤ hi) :
    let call := ownerRegisterAtom D cert hmst I f right z lo hi pos st
    OwnerLocalCostInv D cert hmst I call.val.2 lcuts ghost ∧
    OwnerFamilySFMInv D cert hmst I call.val.2
      (Function.update fcuts f (familySplitCuts (fcuts f) lo hi pos.val)) ∧
    (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val.2 ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost + 33000 := by
  let a := I.familyOrder f pos
  let stR : OwnerSchedulerState D cert hmst I :=
    {st with registered := Function.update st.registered a true
             deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ)}
  let s1 := familyFirstSplit sfm lo pos
  let s2 := familySecondSplit s1.val hi pos
  let st2 : OwnerSchedulerState D cert hmst I :=
    {stR with familySFM := Function.update stR.familySFM f (some s2.val)}
  let fcuts2 := Function.update fcuts f (familySplitCuts (fcuts f) lo hi pos.val)
  have hsplit := family_run_splits_amortized sfm (st.familyKeys f) (fcuts f) (hf.vc f)
    (hf.valid f sfm hslot) lo hi pos hlo hhi hrun
  have hlR : OwnerLocalCostInv D cert hmst I stR lcuts ghost := hl
  have hfR : OwnerFamilySFMInv D cert hmst I stR fcuts := ⟨hf.vc,hf.valid⟩
  have hl2 : OwnerLocalCostInv D cert hmst I st2 lcuts ghost := hl
  have hf2 : OwnerFamilySFMInv D cert hmst I st2 fcuts2 :=
    ownerFamilySFMInv_replace D cert hmst I stR fcuts hfR f s2.val _ hsplit.1 hsplit.2.1
  have hresource := ownerFamilyResource_update D cert hmst I stR ghost f sfm s2.val hslot
    (s1.cost+s2.cost) hsplit.2.2
  let leftStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if hp : lo < pos.val then
      ownerBoundaryPosting D cert hmst I (I.rep (I.familyOrder f ⟨pos.val-1,by omega⟩))
        right z (I.diameter a) (I.gap f (pos.val-1)) s
    else Comp.pure s
  let rightStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if hp : pos.val < hi ∧ pos.val+1 < I.familySize f then
      ownerBoundaryPosting D cert hmst I (I.rep (I.familyOrder f ⟨pos.val+1,hp.2⟩))
        right z (I.diameter a) (I.gap f pos.val) s
    else Comp.pure s
  have hleft : ∀ s, OwnerLocalCostInv D cert hmst I s lcuts ghost → OwnerFamilySFMInv D cert hmst I s fcuts2 →
      OwnerLocalCostInv D cert hmst I (leftStep s).val lcuts ghost ∧
      OwnerFamilySFMInv D cert hmst I (leftStep s).val fcuts2 ∧
      ((leftStep s).cost : ℝ) + ownerSchedulerPotential D cert hmst I (leftStep s).val ghost ≤
        ownerSchedulerPotential D cert hmst I s ghost + 16005 := by
    intro s hls hfs
    dsimp only [leftStep]
    split_ifs
    · exact ownerBoundaryPosting_amortized D cert hmst I _ _ _ _ _ s lcuts ghost hls fcuts2 hfs
    · exact ⟨hls,hfs,by simp only [Comp.pure_cost,Comp.pure_val,Nat.cast_zero,zero_add]; linarith⟩
  have hright : ∀ s, OwnerLocalCostInv D cert hmst I s lcuts ghost → OwnerFamilySFMInv D cert hmst I s fcuts2 →
      OwnerLocalCostInv D cert hmst I (rightStep s).val lcuts ghost ∧
      OwnerFamilySFMInv D cert hmst I (rightStep s).val fcuts2 ∧
      ((rightStep s).cost : ℝ) + ownerSchedulerPotential D cert hmst I (rightStep s).val ghost ≤
        ownerSchedulerPotential D cert hmst I s ghost + 16005 := by
    intro s hls hfs
    dsimp only [rightStep]
    split_ifs
    · exact ownerBoundaryPosting_amortized D cert hmst I _ _ _ _ _ s lcuts ghost hls fcuts2 hfs
    · exact ⟨hls,hfs,by simp only [Comp.pure_cost,Comp.pure_val,Nat.cast_zero,zero_add]; linarith⟩
  have hL := hleft st2 hl2 hf2
  have hR := hright (leftStep st2).val hL.1 hL.2.1
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.realAdd_val,
      Comp.realMax_val,Comp.pure_val,stR,st2,s1,s2,familyFirstSplit,familySecondSplit,a,
      leftStep,rightStep,ownerBoundaryPosting,hslot]
  have hcost : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).cost =
      3 + (s1.cost + (s2.cost + (1 + ((leftStep st2).cost + (rightStep (leftStep st2).val).cost)))) := by
    simp only [ownerRegisterAtom,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,
      Comp.emit_cost,Comp.emit_val,Comp.realAdd_val,Comp.realAdd_cost,Comp.realMax_val,Comp.realMax_cost,
      Comp.pure_cost,Comp.pure_val,stR,st2,s1,s2,familyFirstSplit,familySecondSplit,a,
      leftStep,rightStep,ownerBoundaryPosting,hslot]
    split_ifs <;> simp_all only [Comp.bind_cost',Comp.bind_val',Comp.realAdd_val,Comp.realAdd_cost,
      Comp.realMax_val,Comp.realMax_cost,Comp.pure_cost,Comp.pure_val] <;> omega
  refine ⟨?_,?_,?_⟩
  · rw [heq]; exact hR.1
  · rw [heq]; exact hR.2.1
  · rw [heq,hcost]
    have hpR : ownerSchedulerPotential D cert hmst I stR ghost = ownerSchedulerPotential D cert hmst I st ghost := rfl
    have hLcost := hL.2.2
    have hRcost := hR.2.2
    dsimp only [st2] at hLcost hRcost ⊢
    rw [hpR] at hresource
    push_cast at hresource ⊢
    linarith
end SSSP.Auxiliary
