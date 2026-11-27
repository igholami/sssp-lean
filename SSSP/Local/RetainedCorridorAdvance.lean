import SSSP.Local.RetainedCorridorCandidate
import SSSP.Local.RetainedOwnerParentNonroot
import SSSP.Local.OwnerDepthNonroot

/-! One actual parent step on the higher-depth corridor endpoint. The output
is a fixed register bundle: two vertex words, one edge word, one child-handle word, and two reals. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure CorridorPosition (G : Multigraph) where
  left : Fin G.n
  right : Fin G.n
  best : CorridorCandidate G
  crossedWeight : ℝ

@[inline] noncomputable def advanceCorridorMaximum (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) : Comp (CorridorPosition G) :=
  (input.readDepth x).bindCertified fun dx dx_eq=>
  (input.readDepth y).bindCertified fun dy dy_eq=>
  (Comp.emit .wordCmp (decide (dy≤dx))).bindCertified fun choice choice_eq=>
  (Comp.branchValue choice).bindCertified fun higher higher_eq=>
    if takeLeft : higher=true then
      have ordered : (rootedOfTree T root).depth y≤(rootedOfTree T root).depth x :=by
        have raw:=takeLeft
        rw [higher_eq,Comp.branchValue_val,choice_eq,Comp.emit_val,decide_eq_true_eq] at raw
        rw [dy_eq,dx_eq,input.readDepth_spec,input.readDepth_spec] at raw
        exact raw
      have nonroot : x≠root:=rootedDepth_nonroot_of_ge T root x y different ordered
      Comp.bind (Comp.invoke fun _=>readOwnerParentCandidate input x nonroot) fun edge=>
      Comp.bind (Comp.invoke fun _=>chooseCorridorCandidate best edge) fun chosen=>
      Comp.bind (readOwnerParentNonroot input x nonroot) fun parent=>
        Comp.bind (Comp.emit .realCopy edge.weight) fun crossed=>Comp.pure ⟨parent,y,chosen,crossed⟩
    else
      have ordered : (rootedOfTree T root).depth x≤(rootedOfTree T root).depth y :=by
        have raw:=takeLeft
        rw [higher_eq,Comp.branchValue_val,choice_eq,Comp.emit_val,decide_eq_true_eq] at raw
        rw [dy_eq,dx_eq,input.readDepth_spec,input.readDepth_spec] at raw
        omega
      have nonroot : y≠root:=rootedDepth_nonroot_of_ge T root y x (Ne.symm different) ordered
      Comp.bind (Comp.invoke fun _=>readOwnerParentCandidate input y nonroot) fun edge=>
      Comp.bind (Comp.invoke fun _=>chooseCorridorCandidate best edge) fun chosen=>
      Comp.bind (readOwnerParentNonroot input y nonroot) fun parent=>
        Comp.bind (Comp.emit .realCopy edge.weight) fun crossed=>Comp.pure ⟨x,parent,chosen,crossed⟩

 theorem advanceCorridorMaximum_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) :
    (advanceCorridorMaximum input x y best different).cost≤37 :=by
  unfold advanceCorridorMaximum
  simp only [Comp.bindCertified_cost,RetainedMSTSelectionInput.readDepth_cost,Comp.emit_cost,Comp.branchValue_cost]
  split <;> simp only [Comp.bind_cost',Comp.invoke_cost,readOwnerParentCandidate_cost,
    readOwnerParentNonroot_cost,Comp.emit_cost,Comp.pure_cost]
  all_goals
    calc
      _ ≤4+(4+(1+(1+((1+10)+((1+9)+(5+(1+0))))))) :=by
        gcongr
        exact chooseCorridorCandidate_cost _ _
      _=37:=by decide

end SSSP.Local
