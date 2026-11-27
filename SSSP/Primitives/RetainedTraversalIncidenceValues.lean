import SSSP.Primitives.RetainedTraversalIncidence
import SSSP.Primitives.RetainedIncidenceSemantics

/-! Erased value and cursor facts for the executed incidence visitor. Endpoint
functions in these statements denote the actual input cells; the algorithm
uses only the charged readers in `visitIncidence`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalRowFrame
open SSSP.Model
variable {capacity handles : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior} {current : Fin G.n}
    {params : RetainedTraversalRowParams current}

 theorem visitIncidence_val (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params) :
    (visitIncidence input count_eq eligible handle frame).val=
      let edge:=incidenceEdgeSpec count_eq handle
      let neighbor:=incidenceTargetSpec count_eq handle
      if unseen : frame.state.owner.cells[neighbor.val]'
          (by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0 then
        if (eligible current neighbor edge).val then (frame.enqueueNeighbor neighbor edge unseen).val else frame
      else frame :=by
  let edge:=incidenceEdgeSpec count_eq handle
  let neighbor:=incidenceTargetSpec count_eq handle
  by_cases fresh : frame.state.owner.cells[neighbor.val]'(by rw [frame.state.owner.size_eq];exact neighbor.isLt)=0
  all_goals
    by_cases allowed : (eligible current neighbor edge).val=true
    all_goals
      by_cases forward : incidenceForwardSpec handle.val=true
      all_goals
        simp only [neighbor,edge,incidenceTargetSpec,forward,Bool.false_eq_true,↓reduceIte] at fresh allowed
        simp [visitIncidence,Comp.bindCertified,neighbor,edge,incidenceTargetSpec,
          decodeRetainedIncidence_val,forward,readRetainedScalar_val,fresh,allowed]

 theorem visitIncidence_head (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params) :
    (visitIncidence input count_eq eligible handle frame).val.state.headWord=frame.state.headWord :=by
  rw [visitIncidence_val]
  dsimp only
  split_ifs <;>simp only [enqueueNeighbor_head]

 theorem visitIncidence_written (input : ReadonlyGraphInput capacity G layout.live)
    (count_eq : handles=2*G.m) (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (handle : Fin handles) (frame : RetainedTraversalRowFrame layout current params) :
    frame.state.queue.written≤(visitIncidence input count_eq eligible handle frame).val.state.queue.written :=by
  rw [visitIncidence_val]
  dsimp only
  split_ifs
  all_goals try simp only [enqueueNeighbor_written]
  all_goals omega
end SSSP.Primitives.RetainedTraversalRowFrame
