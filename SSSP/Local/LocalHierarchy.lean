import SSSP.Local.RuntimeGeneralLinkCount
import SSSP.Local.StoredLocalSmallCost
import SSSP.Local.StoredLocalSmallProperties
import SSSP.Local.LocalLogBounds
import SSSP.Local.StoredLocalCase

/-! Algorithm 3 executes the retained general or bounded local implementation. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams

noncomputable def constructLocalGeneral (G : PosGraph) (hN : 2*(L G.n)^4<G.n) :
    Comp (LocalHierarchyResult G) := constructRuntimeLocalGeneral G hN

noncomputable def constructLocalReference (G : PosGraph) : Comp (LocalHierarchyResult G) :=
  if hN : 2*(L G.n)^4<G.n then constructLocalGeneral G hN else constructLocalSmallStored G

noncomputable def dispatchStoredLocalCase (G : PosGraph) (choice : StoredLocalCase G.n) :
    Comp (LocalHierarchyResult G) :=by
  let flag:=Comp.emit .arrayRead choice.general
  let branch:=Comp.emit .branch flag.val
  let run : Comp (LocalHierarchyResult G) :=if h : branch.val=true then
    constructLocalGeneral G (of_decide_eq_true (choice.general_eq.symm.trans h))
    else constructLocalSmallStored G
  exact {val:=run.val,trace:=flag.trace++branch.trace++[.call]++run.trace}

theorem dispatchStoredLocalCase_val (G : PosGraph) (choice : StoredLocalCase G.n) :
    (dispatchStoredLocalCase G choice).val=(constructLocalReference G).val :=by
  unfold dispatchStoredLocalCase constructLocalReference
  simp only [Comp.emit_val,choice.general_eq,decide_eq_true_eq]

theorem dispatchStoredLocalCase_cost (G : PosGraph) (choice : StoredLocalCase G.n) :
    (dispatchStoredLocalCase G choice).cost=3+(constructLocalReference G).cost :=by
  unfold dispatchStoredLocalCase constructLocalReference
  simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.emit,
    choice.general_eq,decide_eq_true_eq]

noncomputable def constructLocal (G : PosGraph) : Comp (LocalHierarchyResult G) :=
  Comp.bind (Comp.emit .call ()) fun _=>
  Comp.bind (buildStoredLocalCase G.n) fun choice=>
  Comp.bind (Comp.emit .call ()) fun _=>dispatchStoredLocalCase G choice

theorem constructLocal_val (G : PosGraph) :
    (constructLocal G).val=(constructLocalReference G).val :=by
  simp only [constructLocal,Comp.bind_val',Comp.emit_val,dispatchStoredLocalCase_val]

theorem constructLocal_cost (G : PosGraph) :
    (constructLocal G).cost=(buildStoredLocalCase G.n).cost+5+(constructLocalReference G).cost :=by
  simp only [constructLocal,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,
    dispatchStoredLocalCase_cost]
  omega

/-- Absolute coefficient for the operation traces in Lemma 5.10. -/
def C_loc : ℝ := 1502000

/-- Both implementations meet the local bound with no operation-count premise. -/
theorem constructLocalReference_cost_le (G : PosGraph) :
    ((constructLocalReference G).cost : ℝ)≤
      (1500000 : ℝ)*((G.m : ℝ)+(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4)))) := by
  unfold constructLocalReference
  split_ifs with hN
  · exact constructRuntimeLocalGeneral_cost G hN
  · have hs := constructLocalSmallStored_cost_le G (le_of_not_gt hN)
    have hn0 : (0 : ℝ)≤G.n := Nat.cast_nonneg _
    have hm0 : (0 : ℝ)≤G.m := Nat.cast_nonneg _
    have hll := mul_le_mul_of_nonneg_left (one_add_loglog_ge_two G.n) hn0
    generalize hc : (constructLocalSmallStored G).cost = smallCost at hs ⊢
    nlinarith only [hs,hll,hn0,hm0]
theorem constructLocal_cost_le (G : PosGraph) :
    ((constructLocal G).cost : ℝ)≤
      C_loc*((G.m : ℝ)+(G.n : ℝ)*(1+Real.logb 2 (Real.logb 2 ((G.n : ℝ)+4)))) :=by
  have href:=constructLocalReference_cost_le G
  have hs:=buildStoredLocalCase_cost G.n
  have hsetup : ((buildStoredLocalCase G.n).cost : ℝ)≤1000*((G.n : ℝ)+1) :=by exact_mod_cast hs
  have hll:=one_add_loglog_ge_two G.n
  have hnll:=mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg G.n : (0 : ℝ)≤G.n)
  have hm : (0 : ℝ)≤G.m :=Nat.cast_nonneg _
  have hn : (1 : ℝ)≤G.n :=by exact_mod_cast G.n_pos
  rw [constructLocal_cost]
  push_cast
  unfold C_loc
  nlinarith only [href,hsetup,hll,hnll,hm,hn]

theorem constructLocal_links_length (G : PosGraph) :
    (constructLocal G).val.H.links.length=(constructLocal G).val.D.M :=by
  have href : (constructLocalReference G).val.H.links.length=(constructLocalReference G).val.D.M :=by
    by_cases hN : 2*(L G.n)^4<G.n
    · have he : constructLocalReference G=constructLocalGeneral G hN :=by
        simp only [constructLocalReference,dif_pos hN]
      exact Eq.mpr (congrArg (fun run : Comp (LocalHierarchyResult G)=>
        run.val.H.links.length=run.val.D.M) he) (constructRuntimeLocalGeneral_links_length G hN)
    · have he : constructLocalReference G=constructLocalSmallStored G :=by
        simp only [constructLocalReference,dif_neg hN]
      exact Eq.mpr (congrArg (fun run : Comp (LocalHierarchyResult G)=>
        run.val.H.links.length=run.val.D.M) he) (constructLocalSmallStored_links_length G)
  exact Eq.mpr (congrArg (fun result : LocalHierarchyResult G=>result.H.links.length=result.D.M)
    (constructLocal_val G)) href
end SSSP.Local
