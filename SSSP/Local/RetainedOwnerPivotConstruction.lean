import SSSP.Local.RetainedOwnerPivotCriterion
import SSSP.Local.RetainedOwnerFrameSizes
import SSSP.Local.RetainedOwnerSubtreeCountsSelf

/-! Complete retained pivot construction: separator marking, subtree counts,
active-edge degrees, and branch closure. Each executed stage consumes the
previous returned columns. Only current columns and their live frame return. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem separatorRoom (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+9+3*input.graph.nWord ≤ capacity) :
    input.graph.arena.cursor+6+2*input.graph.nWord ≤ capacity :=by omega

private theorem degreeRoom (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+9+3*input.graph.nWord ≤ capacity) :
    (buildOwnerSeparator input b (separatorRoom input space)).val.frame.graph.arena.cursor+3+
      (buildOwnerSeparator input b (separatorRoom input space)).val.frame.graph.nWord ≤ capacity :=by
  rw [buildOwnerSeparator_cursor,buildOwnerSeparator_nWord]
  omega

noncomputable def buildOwnerPivots (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+9+3*input.graph.nWord ≤ capacity) :
    Comp (DegreeOutput (buildOwnerSeparator input b (separatorRoom input space)).val.frame
      (buildDegreeColumn (buildOwnerSeparator input b (separatorRoom input space)).val.frame
        (degreeRoom input b space)).val) :=by
  let separator:=Comp.invoke fun _=>buildOwnerSeparator input b (separatorRoom input space)
  let counted:=Comp.invoke fun _=>buildSubtreeCounts separator.val.frame separator.val.state
  let degrees:=Comp.invoke fun _=>buildSteinerDegrees separator.val.frame counted.val (degreeRoom input b space)
  let pivots:=Comp.invoke fun _=>buildPivotFlags degrees.val.frame degrees.val.state
  exact {
    val:={frame:=degrees.val.frame,state:=pivots.val,totalMarks:=degrees.val.totalMarks,frame_eq:=degrees.val.frame_eq}
    trace:=separator.trace++counted.trace++degrees.trace++pivots.trace }

 theorem buildOwnerPivots_cost (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+9+3*input.graph.nWord ≤ capacity) :
    (buildOwnerPivots input b space).cost ≤ 170*input.graph.nWord+97 :=by
  let separator:=buildOwnerSeparator input b (separatorRoom input space)
  let counted:=buildSubtreeCounts separator.val.frame separator.val.state
  let degrees:=buildSteinerDegrees separator.val.frame counted.val (degreeRoom input b space)
  let pivots:=buildPivotFlags degrees.val.frame degrees.val.state
  have hs:=buildOwnerSeparator_cost input b (separatorRoom input space)
  have hc:=buildSubtreeCounts_cost separator.val.frame separator.val.state
  have hd:=buildSteinerDegrees_cost separator.val.frame counted.val (degreeRoom input b space)
  have hp:=buildPivotFlags_cost degrees.val.frame degrees.val.state
  change separator.cost ≤ 62*input.graph.nWord+54 at hs
  change counted.cost ≤ 43*separator.val.frame.graph.nWord+8 at hc
  change degrees.cost ≤ 46*separator.val.frame.graph.nWord+27 at hd
  change pivots.cost ≤ 19*degrees.val.frame.graph.nWord+4 at hp
  have firstSize : separator.val.frame.graph.nWord=input.graph.nWord:=rfl
  have secondSize : degrees.val.frame.graph.nWord=input.graph.nWord:=rfl
  conv at hc=>rhs;rw [firstSize]
  conv at hd=>rhs;rw [firstSize]
  conv at hp=>rhs;rw [secondSize]
  unfold buildOwnerPivots
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>separator).cost+(Comp.invoke fun _=>counted).cost+
    (Comp.invoke fun _=>degrees).cost+(Comp.invoke fun _=>pivots).cost ≤ _
  simp only [Comp.invoke_cost]
  omega

 theorem buildOwnerPivots_correct {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (input : RetainedMSTSelectionInput G.toMultigraph T G.defaultRoot capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+9+3*input.graph.nWord ≤ capacity) (v : Fin G.n) :
    (buildOwnerPivots input b space).val.state.values.markedValue v=true ↔v∈pivotSetA G T b :=by
  let separator:=(buildOwnerSeparator input b (separatorRoom input space)).val
  let counted:=(buildSubtreeCounts separator.frame separator.state).val
  have markSpec : ∀u,counted.markedValue u=true ↔u∈markSetA0 G T b :=by
    intro u
    change (buildSubtreeCounts separator.frame separator.state).val.markedValue u=true ↔_
    rw [(buildSubtreeCounts_correct separator.frame separator.state).1 u]
    exact buildOwnerSeparator_correct input b (separatorRoom input space) u
  have counts : ∀u,counted.pendingValue u=markedSubtreeCount (rootedOfTree T G.defaultRoot) counted.markedValue u :=
    buildSubtreeCounts_self separator.frame separator.state
  change (buildPivotFlags (buildSteinerDegrees separator.frame counted (degreeRoom input b space)).val.frame
    (buildSteinerDegrees separator.frame counted (degreeRoom input b space)).val.state).val.values.markedValue v=true ↔_
  exact buildPivotFlags_correct separator.frame counted b (degreeRoom input b space) markSpec counts v

 theorem buildOwnerPivots_cursor (input : RetainedMSTSelectionInput G T root capacity live) (b : ℕ)
    (space : input.graph.arena.cursor+9+3*input.graph.nWord ≤ capacity) :
    (buildOwnerPivots input b space).val.frame.graph.arena.cursor=
      input.graph.arena.cursor+9+3*input.graph.nWord :=by
  change (buildSteinerDegrees (buildOwnerSeparator input b (separatorRoom input space)).val.frame
    (buildSubtreeCounts (buildOwnerSeparator input b (separatorRoom input space)).val.frame
      (buildOwnerSeparator input b (separatorRoom input space)).val.state).val (degreeRoom input b space)).val.frame.graph.arena.cursor=_
  rw [buildSteinerDegrees_cursor,buildOwnerSeparator_cursor,buildOwnerSeparator_nWord]
  omega

end SSSP.Local.RetainedOwnerResidual
