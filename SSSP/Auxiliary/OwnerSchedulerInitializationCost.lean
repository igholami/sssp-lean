import SSSP.Auxiliary.OwnerIndexResourceBounds
import SSSP.Auxiliary.OwnerSchedulerExitResource
import SSSP.Auxiliary.OwnerFamilySchedule
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerZeroGhosts (I : OwnerSchedulerIndex D cert hmst) : OwnerCostGhosts D cert hmst I :=
  fun _ => {clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0}

 theorem ownerInitializeLocals_cost (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerInitializeLocals D cert hmst I as st).cost =
      (as.map (fun a => (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).cost + 1)).sum := by
  induction as generalizing st with
  | nil => rfl
  | cons a rest ih =>
    simp only [ownerInitializeLocals,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,List.map_cons,List.sum_cons]
    rw [ih]
    omega

 theorem ownerInitializeFamilies_cost (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerInitializeFamilies D cert hmst I fs st).cost =
      (fs.map (fun f => (splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).cost + 3)).sum := by
  induction fs generalizing st with
  | nil => rfl
  | cons f rest ih =>
    simp only [ownerInitializeFamilies,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,List.map_cons,List.sum_cons]
    rw [ih]
    omega

 theorem ownerInitializeLocals_fresh (I : OwnerSchedulerIndex D cert hmst)
    (as : List (Fin I.A)) (st : OwnerSchedulerState D cert hmst I) :
    ∀ a ∈ as, (ownerInitializeLocals D cert hmst I as st).val.localState a =
      some (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val := by
  induction as generalizing st with
  | nil => intro a ha; cases ha
  | cons a rest ih =>
    intro c hc
    let st1 : OwnerSchedulerState D cert hmst I :=
      {st with localState := Function.update st.localState a (some (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val)}
    change (ownerInitializeLocals D cert hmst I rest st1).val.localState c = _
    by_cases hcr : c ∈ rest
    · exact ih st1 c hcr
    · have he : c = a := (List.mem_cons.mp hc).resolve_right hcr
      subst c
      rw [(ownerInitializeLocals_slots D cert hmst I rest st1).2.1 a hcr]
      exact Function.update_self _ _ _

 theorem ownerInitializeFamilies_fresh (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I) :
    ∀ f ∈ fs, (ownerInitializeFamilies D cert hmst I fs st).val.familySFM f =
      some (splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).val := by
  induction fs generalizing st with
  | nil => intro f hf; cases hf
  | cons f rest ih =>
    intro g hg
    let sfm := (splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).val
    let st1 : OwnerSchedulerState D cert hmst I :=
      {st with
        familySFM := Function.update st.familySFM f (some sfm)
        pieces := Function.update st.pieces f [.unreg 0 (I.familySize f - 1)]}
    change (ownerInitializeFamilies D cert hmst I rest st1).val.familySFM g = _
    by_cases hgr : g ∈ rest
    · exact ih st1 g hgr
    · have he : g = f := (List.mem_cons.mp hg).resolve_right hgr
      subst g
      rw [(ownerInitializeFamilies_slots D cert hmst I rest st1).2.1 f hgr]
      exact Function.update_self _ _ _

/-- Both actual heterogeneous allocation passes pay their fresh resources
before the initial native offers are posted. -/
theorem ownerInitialize_allocation_resources (I : OwnerSchedulerIndex D cert hmst)
    (hc0 : ∀ a, (I.bundle a).onh.c0 ≤ 2) :
    let locals := ownerInitializeLocals D cert hmst I (List.finRange I.A) (ownerEmptyState D cert hmst I)
    let families := ownerInitializeFamilies D cert hmst I (List.finRange I.F) locals.val
    (locals.cost : ℝ) + (families.cost : ℝ) +
      ownerSchedulerPotential D cert hmst I families.val (ownerZeroGhosts D cert hmst I) ≤
      135010000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  let locals := ownerInitializeLocals D cert hmst I (List.finRange I.A) (ownerEmptyState D cert hmst I)
  let families := ownerInitializeFamilies D cert hmst I (List.finRange I.F) locals.val
  have hlocal : ∀ a : Fin I.A, families.val.localState a =
      some (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val := by
    intro a
    rw [(ownerInitializeFamilies_slots D cert hmst I (List.finRange I.F) locals.val).2.2]
    exact ownerInitializeLocals_fresh D cert hmst I _ _ a (List.mem_finRange a)
  have hfamily := ownerInitializeFamilies_fresh D cert hmst I (List.finRange I.F) locals.val
  have hlocost : (locals.cost : ℝ) =
      (∑ a : Fin I.A, ((initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).cost : ℝ)) + I.A := by
    have hh := ownerInitializeLocals_cost D cert hmst I (List.finRange I.A) (ownerEmptyState D cert hmst I)
    have hs := List.sum_ofFn (f := fun a : Fin I.A => (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).cost + 1)
    simp only [List.ofFn_eq_map] at hs
    rw [hs] at hh
    dsimp only [locals]
    rw [hh]
    simp [Finset.sum_add_distrib]
  have hfamcost : (families.cost : ℝ) =
      (∑ f : Fin I.F, ((splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).cost : ℝ)) + 3 * I.F := by
    have hh := ownerInitializeFamilies_cost D cert hmst I (List.finRange I.F) locals.val
    have hs := List.sum_ofFn (f := fun f : Fin I.F =>
      (splitFindminSFM.init (k := I.familySize f) (hk := I.familySize_pos f) (fun _ => ⊤)).cost + 3)
    simp only [List.ofFn_eq_map] at hs
    rw [hs] at hh
    dsimp only [families]
    rw [hh]
    simp [mul_comm,Finset.sum_add_distrib]
  have he : ownerSchedulerPotential D cert hmst I families.val (ownerZeroGhosts D cert hmst I) =
      (∑ f : Fin I.F, (splitFindminSFM.remCost (splitFindminSFM.init (k := I.familySize f)
        (hk := I.familySize_pos f) (fun _ => ⊤)).val : ℝ)) +
      2 * ∑ a : Fin I.A, evalPot (I.bundle a).onh
        (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val
        (ownerZeroGhosts D cert hmst I a) (fun _ => False) := by
    have hf : ownerFamilyRemaining D cert hmst I families.val = fun f =>
        splitFindminSFM.remCost (splitFindminSFM.init (k := I.familySize f)
          (hk := I.familySize_pos f) (fun _ => ⊤)).val := by
      funext f
      unfold ownerFamilyRemaining
      rw [hfamily f (List.mem_finRange f)]
    have hl : ownerLocalPotential D cert hmst I families.val (ownerZeroGhosts D cert hmst I) =
        fun a => evalPot (I.bundle a).onh
          (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val
          (ownerZeroGhosts D cert hmst I a) (fun _ => False) := by
      funext a
      unfold ownerLocalPotential
      rw [hlocal a]
    rw [ownerSchedulerPotential,hf,hl]
    push_cast
    rfl
  have hl := ownerIndex_local_initial_resources D cert hmst I hc0
  have hf := ownerIndex_family_initial_resources D cert hmst I
  dsimp only [ownerZeroGhosts] at he
  dsimp only at hl
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hl hf
  have ha : (I.A : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast ownerIndex_A_le D cert hmst I
  have hF : (I.F : ℝ) ≤ (G.n : ℝ) := by
    exact_mod_cast (ownerIndex_F_le D cert hmst I).trans (ownerIndex_A_le D cert hmst I)
  have hn : (G.n : ℝ) ≤ (G.n : ℝ) * tau G.n := by
    nlinarith [tau_ge_two G.n,Nat.cast_nonneg (α := ℝ) G.n]
  have hm : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have hk : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
  have hknt := mul_le_mul_of_nonneg_right hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) G.n) (tau_pos G.n).le)
  change (locals.cost : ℝ) + (families.cost : ℝ) + _ ≤ _
  rw [hlocost,hfamcost,he]
  nlinarith

noncomputable def ownerAllocatedState (I : OwnerSchedulerIndex D cert hmst) :
    OwnerSchedulerState D cert hmst I :=
  (ownerInitializeFamilies D cert hmst I (List.finRange I.F)
    (ownerInitializeLocals D cert hmst I (List.finRange I.A) (ownerEmptyState D cert hmst I)).val).val

theorem ownerAllocated_localState (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A) :
    (ownerAllocatedState D cert hmst I).localState a =
      some (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val := by
  rw [ownerAllocatedState,(ownerInitializeFamilies_slots D cert hmst I _ _).2.2]
  exact ownerInitializeLocals_fresh D cert hmst I _ _ a (List.mem_finRange a)

theorem ownerAllocated_localCostInv (I : OwnerSchedulerIndex D cert hmst) :
    ∃ cuts, OwnerLocalCostInv D cert hmst I (ownerAllocatedState D cert hmst I) cuts
      (ownerZeroGhosts D cert hmst I) := by
  let cuts := fun a : Fin I.A => Classical.choose (initEvalState_spec (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤))
  have hspec := fun a : Fin I.A => Classical.choose_spec (initEvalState_spec (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤))
  refine ⟨cuts,?_⟩
  intro a t ht
  have he : t = (initEvalState (I.bundle a).onh (I.localN_pos a) (fun _ => ⊤)).val :=
    Option.some.inj (ht.symm.trans (ownerAllocated_localState D cert hmst I a))
  subst t
  refine ⟨(hspec a).1,?_⟩
  refine ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ hs => ?_⟩
  rw [(hspec a).2.2.2.1] at hs
  cases hs

theorem ownerAllocated_familySFMInv (I : OwnerSchedulerIndex D cert hmst) :
    ∃ cuts, OwnerFamilySFMInv D cert hmst I (ownerAllocatedState D cert hmst I) cuts := by
  let st1 := (ownerInitializeLocals D cert hmst I (List.finRange I.A) (ownerEmptyState D cert hmst I)).val
  have hl := ownerInitializeLocals_familyStateInv D cert hmst I (List.finRange I.A)
    (ownerEmptyState D cert hmst I) (ownerEmptyState_familyStateInv D cert hmst I)
  obtain ⟨_,hk,_,hr⟩ := ownerInitializeLocals_familyFields D cert hmst I (List.finRange I.A) (ownerEmptyState D cert hmst I)
  have hk' : ∀ f, st1.familyKeys f = fun _ => ⊤ := by intro f; rw [hk]; rfl
  have hr' : ∀ a, st1.registered a = false := by intro a; rw [hr]; rfl
  obtain ⟨cuts,hs,_,_,_⟩ := ownerInitializeFamilies_familyStateInv D cert hmst I (List.finRange I.F) st1 hl hk' hr'
  exact ⟨cuts,hs⟩

theorem ownerSeedUpperBounds_amortized (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts) :
    let call := ownerSeedUpperBounds D cert hmst I vs st
    OwnerLocalCostInv D cert hmst I call.val lcuts ghost ∧
    OwnerFamilySFMInv D cert hmst I call.val fcuts ∧
    (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost + 16001 * (vs.length : ℝ) := by
  induction vs generalizing st with
  | nil => exact ⟨hl,hf,by simp [ownerSeedUpperBounds]⟩
  | cons v rest ih =>
    have hp := ownerPostPending_amortized_cost D cert hmst I v (I.exitIndex.upper v) st lcuts ghost hl fcuts hf
    obtain ⟨hl',hf',hc⟩ := ih (ownerPostPending D cert hmst I v (I.exitIndex.upper v) st).val
      (ownerPostPending_localCostInv D cert hmst I _ _ st lcuts ghost hl)
      (ownerPostPending_familySFMInv D cert hmst I _ _ st fcuts hf)
    refine ⟨hl',hf',?_⟩
    simp only [ownerSeedUpperBounds,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,
      Nat.cast_add,Nat.cast_one,List.length_cons]
    push_cast
    linarith

theorem ownerSeedRootEdges_amortized (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (fcuts : ∀ f : Fin I.F, Finset ℕ) (hf : OwnerFamilySFMInv D cert hmst I st fcuts) :
    let call := ownerSeedRootEdges D cert hmst I es st
    OwnerLocalCostInv D cert hmst I call.val lcuts ghost ∧
    OwnerFamilySFMInv D cert hmst I call.val fcuts ∧
    (call.cost : ℝ) + ownerSchedulerPotential D cert hmst I call.val ghost ≤
      ownerSchedulerPotential D cert hmst I st ghost + 16004 * (es.length : ℝ) := by
  induction es generalizing st with
  | nil => exact ⟨hl,hf,by simp [ownerSeedRootEdges]⟩
  | cons e rest ih =>
    let v := ownerExitHead D cert (auxRoot D cert) e
    let post := ownerPostPending D cert hmst I v ((auxGraph D cert).w e) st
    let next := ownerSeedRootEdges D cert hmst I rest post.val
    have hp := ownerPostPending_amortized_cost D cert hmst I v ((auxGraph D cert).w e) st lcuts ghost hl fcuts hf
    obtain ⟨hl',hf',hc⟩ := ih post.val
      (ownerPostPending_localCostInv D cert hmst I _ _ st lcuts ghost hl)
      (ownerPostPending_familySFMInv D cert hmst I _ _ st fcuts hf)
    have hcost : (ownerSeedRootEdges D cert hmst I (e::rest) st).cost = 3+1+post.cost+next.cost := by
      by_cases hforward : (auxGraph D cert).u e = auxRoot D cert <;>
        simp [ownerSeedRootEdges,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,
          Comp.emit_cost,Comp.emit_val,post,next,v,ownerExitHead,hforward] <;> omega
    have hval : (ownerSeedRootEdges D cert hmst I (e::rest) st).val = next.val :=
      ownerSeedRootEdges_cons_val D cert hmst I e rest st
    dsimp only
    rw [hval,hcost]
    refine ⟨hl',hf',?_⟩
    change (↑(3+1+post.cost+next.cost) : ℝ) +
      ownerSchedulerPotential D cert hmst I next.val ghost ≤ _
    change (post.cost : ℝ) + ownerSchedulerPotential D cert hmst I post.val ghost ≤ _ at hp
    change (next.cost : ℝ) + ownerSchedulerPotential D cert hmst I next.val ghost ≤
      ownerSchedulerPotential D cert hmst I post.val ghost + _ at hc
    push_cast
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

/-- The complete actual initializer, including both native seed passes,
pays its local and family residual resources from a single global bound. -/
theorem ownerInitialize_amortized_cost (I : OwnerSchedulerIndex D cert hmst)
    (hc0 : ∀ a, (I.bundle a).onh.c0 ≤ 2) :
    ∃ lcuts fcuts,
      OwnerLocalCostInv D cert hmst I (ownerInitialize D cert hmst I).val lcuts (ownerZeroGhosts D cert hmst I) ∧
      OwnerFamilySFMInv D cert hmst I (ownerInitialize D cert hmst I).val fcuts ∧
      ((ownerInitialize D cert hmst I).cost : ℝ) +
        ownerSchedulerPotential D cert hmst I (ownerInitialize D cert hmst I).val (ownerZeroGhosts D cert hmst I) ≤
      136000000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  let locals := ownerInitializeLocals D cert hmst I (List.finRange I.A) (ownerEmptyState D cert hmst I)
  let families := ownerInitializeFamilies D cert hmst I (List.finRange I.F) locals.val
  let seeds := ownerSeedUpperBounds D cert hmst I (List.finRange (auxGraph D cert).n) families.val
  let roots := ownerSeedRootEdges D cert hmst I ((auxGraph D cert).adj (auxRoot D cert)) seeds.val
  obtain ⟨lcuts,hl⟩ := ownerAllocated_localCostInv D cert hmst I
  obtain ⟨fcuts,hf⟩ := ownerAllocated_familySFMInv D cert hmst I
  obtain ⟨hl1,hf1,hc1⟩ := ownerSeedUpperBounds_amortized D cert hmst I
    (List.finRange (auxGraph D cert).n) families.val lcuts (ownerZeroGhosts D cert hmst I) hl fcuts hf
  obtain ⟨hl2,hf2,hc2⟩ := ownerSeedRootEdges_amortized D cert hmst I
    ((auxGraph D cert).adj (auxRoot D cert)) seeds.val lcuts (ownerZeroGhosts D cert hmst I) hl1 fcuts hf1
  have hval : (ownerInitialize D cert hmst I).val = roots.val := rfl
  refine ⟨lcuts,fcuts,?_,?_,?_⟩
  · rw [hval]; exact hl2
  · rw [hval]; exact hf2
  · have hcost : (ownerInitialize D cert hmst I).cost =
        (3*I.A+2*I.F+∑ f : Fin I.F, I.familySize f) + locals.cost + families.cost + seeds.cost + roots.cost := by
      simp only [ownerInitialize,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val]
      dsimp only [locals,families,seeds,roots]
      omega
    have ha := ownerInitialize_allocation_resources D cert hmst I hc0
    change (locals.cost : ℝ) + (families.cost : ℝ) +
      ownerSchedulerPotential D cert hmst I families.val (ownerZeroGhosts D cert hmst I) ≤ _ at ha
    have hallocN : 3*I.A+2*I.F+(∑ f : Fin I.F, I.familySize f) ≤ 6*G.n := by
      rw [ownerIndex_familySizes_sum D cert hmst I]
      have hA := ownerIndex_A_le D cert hmst I
      have hF := (ownerIndex_F_le D cert hmst I).trans hA
      omega
    have halloc : ((3*I.A+2*I.F+(∑ f : Fin I.F, I.familySize f) : ℕ) : ℝ) ≤ 6*(G.n : ℝ) := by exact_mod_cast hallocN
    have hn : ((auxGraph D cert).n : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast auxN_le_n D
    have hedges : ((auxGraph D cert).adj (auxRoot D cert)).length ≤ 2*G.m := by
      have hh : ((auxGraph D cert).adj (auxRoot D cert)).length ≤
          ∑ v : Fin (auxGraph D cert).n, ((auxGraph D cert).adj v).length :=
        Finset.single_le_sum (f := fun v : Fin (auxGraph D cert).n => ((auxGraph D cert).adj v).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (auxRoot D cert))
      have hm : (auxGraph D cert).m ≤ G.m := auxMultigraph_m_le D cert
      exact hh.trans ((auxGraph D cert).adj_sum_len.trans (by omega))
    have heR : (((auxGraph D cert).adj (auxRoot D cert)).length : ℝ) ≤ 2*(G.m : ℝ) := by exact_mod_cast hedges
    have hnnt : (G.n : ℝ) ≤ (G.n : ℝ)*tau G.n := by
      nlinarith [tau_ge_two G.n,Nat.cast_nonneg (α := ℝ) G.n]
    have hmnn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
    have hk : (1 : ℝ) ≤ (treeQueryOverhead : ℝ) := by exact_mod_cast treeQueryOverhead_pos
    have hkm := mul_le_mul_of_nonneg_right hk hmnn
    have hknt := mul_le_mul_of_nonneg_right hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) G.n) (tau_pos G.n).le)
    simp only [List.length_finRange] at hc1
    change (seeds.cost : ℝ) + ownerSchedulerPotential D cert hmst I seeds.val (ownerZeroGhosts D cert hmst I) ≤ _ at hc1
    change (roots.cost : ℝ) + ownerSchedulerPotential D cert hmst I roots.val (ownerZeroGhosts D cert hmst I) ≤ _ at hc2
    rw [hcost,hval]
    push_cast
    push_cast at halloc
    nlinarith

end SSSP.Auxiliary

