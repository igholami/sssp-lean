import SSSP.Local.RetainedOwnerPivotConstruction
import SSSP.Local.RetainedOwnerPivotIDsSemantics

/-! Complete physical pivot marking followed by an initialized ID-prefix scan.
All stages retain their actual returned arena and columns. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem pivotRoom (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord ≤ capacity) :
    input.graph.arena.cursor+9+3*input.graph.nWord ≤ capacity :=by omega

private theorem idRoom (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord ≤ capacity) :
    (buildOwnerPivots input b (pivotRoom input space)).val.frame.graph.arena.cursor+3+
      (buildOwnerPivots input b (pivotRoom input space)).val.frame.graph.nWord ≤ capacity :=by
  rw [buildOwnerPivots_cursor]
  have size : (buildOwnerPivots input b (pivotRoom input space)).val.frame.graph.nWord=input.graph.nWord:=rfl
  rw [size]
  omega

noncomputable def buildOwnerPivotIDs (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord ≤ capacity) :=
  let pivots:=Comp.invoke fun _=>buildOwnerPivots input b (pivotRoom input space)
  let ids:=Comp.invoke fun _=>buildPivotIDs pivots.val.frame pivots.val.state (idRoom input b space)
  Comp.mk ids.val (pivots.trace++ids.trace)

 theorem buildOwnerPivotIDs_cost (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord ≤ capacity) :
    (buildOwnerPivotIDs input b space).cost ≤185*input.graph.nWord+117 :=by
  let pivots:=buildOwnerPivots input b (pivotRoom input space)
  have hp:=buildOwnerPivots_cost input b (pivotRoom input space)
  have hi:=buildPivotIDs_cost pivots.val.frame pivots.val.state (idRoom input b space)
  have size : pivots.val.frame.graph.nWord=input.graph.nWord:=rfl
  conv at hi=>rhs;rw [size]
  unfold buildOwnerPivotIDs
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>pivots).cost+
    (Comp.invoke fun _=>buildPivotIDs pivots.val.frame pivots.val.state (idRoom input b space)).cost ≤ _
  simp only [Comp.invoke_cost]
  change pivots.cost ≤ _ at hp
  omega

 theorem buildOwnerPivotIDs_correct {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (input : RetainedMSTSelectionInput G.toMultigraph T G.defaultRoot capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord ≤ capacity) (v : Fin G.n) :
    v∈(buildOwnerPivotIDs input b space).val.state.contents ↔v∈pivotSetA G T b :=by
  change v∈(buildPivotIDs (buildOwnerPivots input b (pivotRoom input space)).val.frame
    (buildOwnerPivots input b (pivotRoom input space)).val.state (idRoom input b space)).val.state.contents ↔_
  rw [buildPivotIDs_mem]
  exact buildOwnerPivots_correct input b (pivotRoom input space) v

 theorem buildOwnerPivotIDs_nodup (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+12+4*input.graph.nWord ≤ capacity) :
    (buildOwnerPivotIDs input b space).val.state.contents.Nodup :=
  buildPivotIDs_nodup _ _ _

end SSSP.Local.RetainedOwnerResidual
