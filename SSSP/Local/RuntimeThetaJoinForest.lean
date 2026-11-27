import SSSP.Local.RuntimeThetaJoinClasses
import SSSP.Local.ClassOrderReconstructionCost

/-! The retained-name θ event stream is consumed by actual integer-bucket
ordering and Kruskal reconstruction. This is the state-to-owner stream of the
local construction; block and corridor streams must be combined separately. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

structure RuntimeThetaJoinForest (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (states : List (Fin computed.prepared.packing.arrays.inverse.size)) where
  events : List (ClassifiedJoinRecord p.grid.grid k)
  originals_eq : events.map ClassifiedJoinRecord.original =
    (buildThetaJoinRecords G T data.decomp index computed.values.threshold
      (states.map computed.prepared.packing.index.symm)).val
  forest : ClassedJoinForest events

noncomputable def buildRuntimeThetaJoinForest (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (states : List (Fin computed.prepared.packing.arrays.inverse.size)) :
    Comp (RuntimeThetaJoinForest p index states) :=
  let events:=buildRuntimeThetaJoinClasses p hmst hlarge index states
  let forest:=buildClassedJoinForest events.val
  { val:={
      events:=events.val
      originals_eq:=buildRuntimeThetaJoinClasses_matches_thetaRecords p hmst hlarge index states
      forest:=forest.val }
    trace:=events.trace++forest.trace }

theorem RuntimeThetaJoinForest.threshold
    {p : RuntimeNamedSupportPrelude G T data computed}
    {k : ℕ} {index : JoinVertex G T data.decomp ≃ Fin k}
    {states : List (Fin computed.prepared.packing.arrays.inverse.size)}
    (out : RuntimeThetaJoinForest p index states) (i : Fin p.grid.grid.len) (u v : Fin k) :
    (out.forest.index.query u v).val ≤ (p.grid.grid.base i : WithTop ℝ) ↔
      Relation.EqvGen (strictThresholdRecordEdge
        (buildThetaJoinRecords G T data.decomp index computed.values.threshold
          (states.map computed.prepared.packing.index.symm)).val
        (2*p.grid.grid.base i)) u v := by
  rw [←out.originals_eq]
  exact out.forest.threshold i u v

theorem buildRuntimeThetaJoinForest_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k) (hk : 1≤k)
    (states : List (Fin computed.prepared.packing.arrays.inverse.size)) :
    (buildRuntimeThetaJoinForest p hmst hlarge index states).cost ≤
      2*p.grid.grid.len+(163+32*(Nat.clog 2 (26*L G.n+2)+1))*states.length+
      3*k*ufB1 k+40*k+1+1100*treeQueryOverhead*(k+states.length+1) := by
  let events:=buildRuntimeThetaJoinClasses p hmst hlarge index states
  let forest:=buildClassedJoinForest events.val
  have he:=buildRuntimeThetaJoinClasses_cost p hmst hlarge index states
  have hl:=buildRuntimeThetaJoinClasses_length p hmst hlarge index states
  have hf:=buildClassedJoinForest_cost events.val hk
  change events.cost≤_ at he
  change events.val.length≤_ at hl
  change forest.cost≤_ at hf
  unfold buildRuntimeThetaJoinForest
  simp only [Comp.cost,List.length_append]
  change events.cost+forest.cost≤_
  nlinarith

end SSSP.Local
