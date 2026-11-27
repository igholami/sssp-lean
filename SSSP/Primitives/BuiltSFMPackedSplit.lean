import SSSP.Primitives.BuiltSFMPackedGeometry
import SSSP.Primitives.SFMPackedSplitFrame

/-! Keep the actual split result and its existing packed root handles.
The root geometry follows from the executed initializer and the split frame;
no tree or cache is reconstructed from a mathematical specification. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] splitSFMPacked

noncomputable def splitBuiltSFMPacked {capacity slots k : ℕ}
    {before cacheBefore : ScalarArena capacity} {live cacheLive : List (ScalarSpan capacity)}
    {dimensions : SFMPackedDimensions slots} {parameters : SFMPackedComponentParameters}
    (out : BuiltSFMPackedForest dimensions parameters k before live)
    (routing : RetainedBlockRouting slots parameters.width cacheBefore cacheLive)
    (position : Fin slots) : Comp (Option (BuiltSFMPackedForest dimensions parameters k before live)) :=
  bindRegisteredOption
    (Comp.invoke fun _=>splitSFMPacked out.forest.state out.forest.roots parameters routing
      dimensions.sizeWord dimensions.sizeWord_eq out.geometry.2.1 out.root_complete position)
    (fun updated returned=>by
      have run : (splitSFMPacked out.forest.state out.forest.roots parameters routing
          dimensions.sizeWord dimensions.sizeWord_eq out.geometry.2.1 out.root_complete position).val=some updated := by
        simpa only [Comp.invoke_val] using returned
      have layout:=splitSFMPacked_layout out.forest.state out.forest.roots parameters routing
        dimensions.sizeWord dimensions.sizeWord_eq out.geometry.2.1 out.root_complete position updated run
      have routingInvariant:=PackedRoutingPrefix.layout_transfer out.forest.roots parameters out.forest.componentCount out.geometry.1 layout
      have nodes : updated.layout.nodes=4*slots:=by rw [layout];exact out.geometry.2.1
      have padded : updated.layout.padded=2*slots:=by rw [layout];exact out.geometry.2.2.1
      exact Comp.pure (some {
        allocation:=out.allocation
        forest:=⟨updated,out.forest.roots,out.forest.componentCount⟩
        geometry:=⟨routingInvariant,nodes,padded,out.geometry.2.2.2.1,out.geometry.2.2.2.2⟩ }))

theorem splitBuiltSFMPacked_cost {capacity slots k : ℕ}
    {before cacheBefore : ScalarArena capacity} {live cacheLive : List (ScalarSpan capacity)}
    {dimensions : SFMPackedDimensions slots} {parameters : SFMPackedComponentParameters}
    (out : BuiltSFMPackedForest dimensions parameters k before live)
    (routing : RetainedBlockRouting slots parameters.width cacheBefore cacheLive)
    (position : Fin slots) :
    (splitBuiltSFMPacked out routing position).cost=
      (splitSFMPacked out.forest.state out.forest.roots parameters routing
        dimensions.sizeWord dimensions.sizeWord_eq out.geometry.2.1 out.root_complete position).cost+2 := by
  unfold splitBuiltSFMPacked
  rw [bindRegisteredOption_pure_cost,Comp.invoke_cost]
  omega

end SSSP.Primitives
