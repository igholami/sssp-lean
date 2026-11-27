import SSSP.Primitives.BuiltSFMPackedForest

/-! Operations retaining the actual packed forest and its frozen roots.
Signed key payloads stay in scalar registers; no semantic key map is executed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] RegisterDyadicState.decrease

noncomputable def decreaseBuiltSFMPacked {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (out : BuiltSFMPackedForest dimensions parameters k before live)
    (position : Fin slots) (value : RegisterKeyEntry k) :
    Comp (BuiltSFMPackedForest dimensions parameters k before live) := by
  let run : Comp (RegisterDyadicState capacity slots k out.allocation.inventory):=
    Comp.invoke fun _=>out.forest.state.decrease position value
  have layout : run.val.layout=out.forest.state.layout := RegisterDyadicState.decrease_layout _ _ _
  have routing:=PackedRoutingPrefix.layout_transfer out.forest.roots parameters out.forest.componentCount out.geometry.1 layout
  have nodes : run.val.layout.nodes=4*slots := by rw [layout];exact out.geometry.2.1
  have padded : run.val.layout.padded=2*slots := by rw [layout];exact out.geometry.2.2.1
  exact {
    val := {
      allocation:=out.allocation
      forest:=⟨run.val,out.forest.roots,out.forest.componentCount⟩
      geometry:=⟨routing,nodes,padded,out.geometry.2.2.2.1,out.geometry.2.2.2.2⟩ }
    trace:=run.trace }

theorem decreaseBuiltSFMPacked_cost {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} (dimensions : SFMPackedDimensions slots)
    (parameters : SFMPackedComponentParameters) (out : BuiltSFMPackedForest dimensions parameters k before live)
    (position : Fin slots) (value : RegisterKeyEntry k) :
    (decreaseBuiltSFMPacked dimensions parameters out position value).cost ≤ 218 := by
  change (Comp.invoke fun _=>out.forest.state.decrease position value).cost ≤ 218
  rw [Comp.invoke_cost]
  have bound:=RegisterDyadicState.decrease_cost out.forest.state position value
  omega

@[inline] noncomputable def findMinBuiltSFMPacked {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} (out : BuiltSFMPackedForest dimensions parameters k before live)
    (position : Fin slots) : Comp (RegisterKeyEntry k) :=
  Comp.invoke fun _=>out.forest.state.findMin position

theorem findMinBuiltSFMPacked_cost {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} (out : BuiltSFMPackedForest dimensions parameters k before live)
    (position : Fin slots) : (findMinBuiltSFMPacked out position).cost ≤ 33 := by
  rw [findMinBuiltSFMPacked,Comp.invoke_cost]
  have bound:=RegisterDyadicState.findMin_cost out.forest.state position
  omega

@[inline] noncomputable def descIdBuiltSFMPacked {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} (out : BuiltSFMPackedForest dimensions parameters k before live)
    (position : Fin slots) : Comp (Fin slots) :=
  Comp.invoke fun _=>out.forest.state.descId position

theorem descIdBuiltSFMPacked_cost {capacity slots k : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)} {dimensions : SFMPackedDimensions slots}
    {parameters : SFMPackedComponentParameters} (out : BuiltSFMPackedForest dimensions parameters k before live)
    (position : Fin slots) : (descIdBuiltSFMPacked out position).cost=11 := by
  rw [descIdBuiltSFMPacked,Comp.invoke_cost,RegisterDyadicState.descId_cost]

end SSSP.Primitives
