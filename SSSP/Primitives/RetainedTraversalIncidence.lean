import SSSP.Primitives.RetainedTraversalRowFrame
import SSSP.Primitives.RetainedIncidenceReaders

/-! One actual incidence visit. It consumes the stored neighbor/owner values,
executes the eligibility routine only for an unseen neighbor, tests its result,
and stores the actual discovered vertex and edge. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity handles : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

@[inline] noncomputable def visitIncidence (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params) :
    Comp (RetainedTraversalRowFrame layout current params) :=
  (decodeRetainedIncidence count_eq handle).bind fun decoded=>
  (if decoded.2 then input.readTarget decoded.1 else input.readSource decoded.1).bind fun neighbor=>
  (readRetainedScalar frame.state.owner frame.state.owner_owned neighbor).bindCertified fun owner ownerSame=>
  (Comp.wordEq owner 0).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if fresh : selected=true then
      have ownerZero : owner=0 :=by
        have correct : decide (owner=0)=true :=comparison.symm.trans (selection.symm.trans fresh)
        exact of_decide_eq_true correct
      have unseen : frame.state.owner.cells[neighbor.val]'
          (by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0 :=by
        exact (ownerSame.trans (readRetainedScalar_val _ _ _)).symm.trans ownerZero
      (Comp.invoke fun _=>eligible current neighbor decoded.1).bind fun allowed=>
      (Comp.emit .wordCmp allowed).bind fun tested=>
      (Comp.branchValue tested).bind fun chosen=>
        if chosen then frame.enqueueNeighbor neighbor decoded.1 unseen else Comp.pure frame
    else Comp.pure frame

 theorem visitIncidence_cost (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost≤B) :
    (visitIncidence input count_eq eligible handle frame).cost≤B+39 :=by
  have asCost {α : Type} (run : Comp α) : run.trace.length=run.cost :=rfl
  simp only [visitIncidence,Comp.bind,Comp.bindCertified,Comp.cost,List.length_append]
  by_cases forward : (decodeRetainedIncidence count_eq handle).val.2=true
  all_goals
    simp only [forward,Bool.false_eq_true,↓reduceIte]
    simp only [asCost,decodeRetainedIncidence_cost,ReadonlyGraphInput.readSource_cost,
      ReadonlyGraphInput.readTarget_cost,Comp.wordEq_val,Comp.branchValue_val,Comp.emit_val]
    split_ifs
    all_goals
      simp only [Comp.cost,List.length_append]
      simp only [asCost,readRetainedScalar_cost,Comp.wordEq_cost,Comp.branchValue_cost,
        Comp.pure_cost,Comp.emit_cost,Comp.invoke_cost,enqueueNeighbor_cost]
      all_goals
        have bodyBound:=bound current
          (if (decodeRetainedIncidence count_eq handle).val.2 then
            (input.readTarget (decodeRetainedIncidence count_eq handle).val.1).val
          else (input.readSource (decodeRetainedIncidence count_eq handle).val.1).val)
          (decodeRetainedIncidence count_eq handle).val.1
        simp only [forward,Bool.false_eq_true,↓reduceIte] at bodyBound
        omega
end SSSP.Primitives.RetainedTraversalRowFrame
