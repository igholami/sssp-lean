import SSSP.Local.StoredLocalTypeISourceCost
import SSSP.Local.RuntimeLocalInnerDataCost
import SSSP.Local.RuntimeLocalWorkBounds

/-! Cost of the executed tiny and middle reconstruction with its complete source. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] buildRuntimeLocalInnerPipeline buildStoredLocalTypeIPrelude
  buildStoredLocalNamedSupports buildRuntimeLocalInnerData

theorem buildRuntimeLocalInnerPipeline_cost_le (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    let owners := (buildStoredLocalNamedSupports G T).val.radial.owners
    ((buildRuntimeLocalInnerPipeline G T hmst hlarge).cost : ℝ)≤
      (40*(localLogK (localB G.n) : ℝ)+312000+
        128*((Nat.clog 2 (26*L G.n+2)+1 : ℕ) : ℝ)+
        258*(runtimeSeparateSteps G T owners : ℝ)+24*(Nat.clog 2 (localB G.n+2) : ℝ)+
        128*((Nat.clog 2 (runtimeSeparateSteps G T owners+3)+1 : ℕ) : ℝ))*(G.n : ℝ)+
      42000*((reducedGraph G T).m : ℝ)+162480*(G.n : ℝ)*tau G.n+12 := by
  let source := buildStoredLocalTypeIPrelude G T hmst hlarge
  let inner := buildRuntimeLocalInnerData source.val.source.supportData source.val.localData hlarge
    (buildStoredLocalTypeIPrelude_gridPresence G T hmst hlarge)
  have hc := buildRuntimeLocalInnerPipeline_cost G T hmst hlarge
  change (buildRuntimeLocalInnerPipeline G T hmst hlarge).cost=source.cost+inner.cost at hc
  have hs := buildStoredLocalTypeIPrelude_cost G T hmst hlarge
  change (source.cost : ℝ)≤_ at hs
  have hi := buildRuntimeLocalInnerData_linear_cost source.val.source.supportData source.val.localData
    hmst hlarge (buildStoredLocalTypeIPrelude_gridPresence G T hmst hlarge)
  change (inner.cost : ℝ)≤_ at hi
  have howners : source.val.source.radial.owners=(buildStoredLocalNamedSupports G T).val.radial.owners := by
    unfold source buildStoredLocalTypeIPrelude
    simp only [Comp.bind_val',Comp.pure_val]
  have hSteps := congrArg (runtimeSeparateSteps G T) howners
  conv at hi => rhs;rw [hSteps]
  rw [hc,Nat.cast_add]
  generalize hsourceCost : source.cost = sourceCost at hs ⊢
  generalize hinnerCost : inner.cost = innerCost at hi ⊢
  nlinarith only [hs,hi]
end SSSP.Local
