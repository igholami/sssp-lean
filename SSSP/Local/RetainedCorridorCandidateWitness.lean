import SSSP.Local.RetainedCorridorCandidate

/-! The retained child handle denotes the candidate's original parent edge.
This is preserved by counted register copying and conditional selection. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

def CorridorCandidate.ParentWitness (input : RetainedMSTSelectionInput G T root capacity live)
    (candidate : CorridorCandidate G) : Prop :=candidate.child≠root ∧
    input.parentEdge.cells[candidate.child.val]'(by rw [input.parentEdge.size_eq];exact candidate.child.isLt)=candidate.id.val+1

 theorem readOwnerParentCandidate_witness (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) :
    CorridorCandidate.ParentWitness input (readOwnerParentCandidate input v nonroot).val :=by
  unfold CorridorCandidate.ParentWitness
  constructor
  · rw [readOwnerParentCandidate_child]
    exact nonroot
  ·
    have nonzero : input.parentEdge.cells[v.val]'(by rw [input.parentEdge.size_eq];exact v.isLt)≠0:=
      mt (input.parentEdge_root v).mp nonroot
    change input.parentEdge.cells[v.val]'_=(readOwnerParentWeight input v nonroot).val.1.val+1
    unfold readOwnerParentWeight
    simp only [Comp.bindCertified_val,Comp.bind_val',Comp.pure_val,Comp.wordSub_val,
      RetainedMSTSelectionInput.readParentEdge,readRetainedScalar_val]
    omega
  
 theorem copyCorridorCandidate_witness (input : RetainedMSTSelectionInput G T root capacity live)
    (candidate : CorridorCandidate G) (valid : candidate.ParentWitness input) :
    (copyCorridorCandidate candidate).val.ParentWitness input :=by rw [copyCorridorCandidate_val];exact valid

 theorem chooseCorridorCandidate_witness (input : RetainedMSTSelectionInput G T root capacity live)
    (left right : CorridorCandidate G) (hl : left.ParentWitness input) (hr : right.ParentWitness input) :
    (chooseCorridorCandidate left right).val.ParentWitness input :=by
  rw [chooseCorridorCandidate_val]
  split
  · exact hr
  · exact hl

end SSSP.Local
