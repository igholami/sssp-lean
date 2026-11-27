import SSSP.Local.RuntimeMiddleGridPresence

/-! Every actual separate-grid base starts at or above its retained block
scale. This erased invariant is derived from the repeated-addition constructor,
including its passage through the actual per-block grid cache. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

 theorem buildStoredSeparateGrid_base_ge (steps : ℕ) (scale : ℝ) (hscale : 0<scale) (cap : Option ℝ)
    (i : Fin (buildStoredSeparateGrid steps scale hscale cap).val.grid.len) :
    scale≤(buildStoredSeparateGrid steps scale hscale cap).val.grid.base i := by
  let points:=doublingPoints (steps+1) scale (Comp.doubleReal steps scale).val
  let cache:=copyScalarList .real 0 points.val
  have bound : i.val<cache.val.size :=i.isLt
  have cacheEq : cache.val.toList=points.val :=copyScalarList_toList .real 0 points.val
  have size : cache.val.size=points.val.length :=by
    simpa only [Array.length_toList] using congrArg List.length cacheEq
  have inside : i.val<points.val.length :=by omega
  have entry : cache.val[i.val]'bound=points.val[i.val]'inside :=by
    have same : cache.val.toList[i.val]'(by rw [Array.length_toList];exact bound)=points.val[i.val]'inside :=by
      simp only [cacheEq]
    simpa only [Array.getElem_toList] using same
  change scale≤cache.val[i.val]
  rw [entry]
  exact (doublingPoints_bounds (steps+1) scale (Comp.doubleReal steps scale).val hscale _
    (List.getElem_mem inside)).2.1

variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed}
attribute [local irreducible] runtimeSeparateSteps

 def RuntimeSeparateLowerBound (prelude : StoredLocalTypeIData p) : Prop :=
  ∀B grid,prelude.separate B=some grid →∀i : Fin grid.grid.len,(p.scales B).val≤grid.grid.base i

 theorem buildRuntimeSeparateGrid_base_ge {mask : RuntimeAlignmentMask p}
    (B : Fin computed.prepared.partition.size) (cutoff : StoredLocalCutoff p mask B)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (hgrid : (buildRuntimeSeparateGrid p B cutoff).val=some grid)
    (i : Fin grid.grid.len) : (p.scales B).val≤grid.grid.base i := by
  unfold buildRuntimeSeparateGrid at hgrid
  simp only [Comp.emit_val] at hgrid
  split at hgrid
  · rename_i ha
    have hns : 2≤(computed.trees B).block.graph.n :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
    have hscale := storedRuntimeBlockScale_pos p B hns
    simp only [Comp.emit_val,Comp.invoke_val,transportSeparateStepRun_eq,Option.some.injEq] at hgrid
    subst grid
    exact buildStoredSeparateGrid_base_ge _ _ hscale _ i
  · simp only [Comp.emit_val] at hgrid
    cases hgrid

 theorem buildStoredLocalTypeIData_lowerBound (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    RuntimeSeparateLowerBound (buildStoredLocalTypeIData p hmst hlarge).val := by
  intro B grid hgrid i
  let cutoffs := (buildStoredLocalCutoffs p hmst hlarge).val
  change (buildRuntimeSeparateGrids p cutoffs.1 cutoffs.2).val B=some grid at hgrid
  rw [buildRuntimeSeparateGrids,buildDependentTable_val] at hgrid
  exact buildRuntimeSeparateGrid_base_ge B (cutoffs.2 B) grid hgrid i

 theorem buildStoredLocalTypeIPrelude_lowerBound (H : PosGraph) (tree : SpanningTree H.toMultigraph)
    (hmst : tree.IsMST) (hlarge : 2*(L H.n)^4<H.n) :
    RuntimeSeparateLowerBound (buildStoredLocalTypeIPrelude H tree hmst hlarge).val.localData := by
  unfold buildStoredLocalTypeIPrelude
  simp only [Comp.bind_val',Comp.pure_val]
  exact buildStoredLocalTypeIData_lowerBound hmst hlarge

end SSSP.Local
