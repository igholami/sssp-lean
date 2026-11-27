import SSSP.Local.RuntimeGlobalJoinEvents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
  (packing : PackedVertexData data.pivotVertices)
  (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
  (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
  (terminal : Fin computed.prepared.packing.arrays.inverse.size → Fin computed.prepared.packing.arrays.inverse.size)

theorem buildRuntimeCorridorJoinClasses_length {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e∈cuts,e∈data.decomp.cutEdges) :
    (buildRuntimeCorridorJoinClasses p index cuts hc).val.length=cuts.length := by
  have h := congrArg List.length (buildRuntimeCorridorJoinClasses_originals p index cuts hc)
  simpa only [List.length_map] using h

theorem buildRuntimeGlobalJoinEvents_length :
    (buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal).val.length ≤
      2*computed.prepared.packing.arrays.inverse.size+cuts.length := by
  let mapping := buildRuntimeJoinEndpointMap (a := packing.inverse.size) terminal
  let theta := buildRuntimeThetaJoinClasses p hmst hlarge (runtimeJoinIndex (computed := computed) packing) (List.finRange _)
  let corridors := buildRuntimeCorridorJoinClasses p (runtimeJoinIndex (computed := computed) packing) cuts hcuts
  let aligned := buildRuntimeAlignedJoinEvents p prelude
    (fun v => mapping.val (Fin.castAdd packing.inverse.size v)) hmst hlarge
  have ht := buildRuntimeThetaJoinClasses_length p hmst hlarge (runtimeJoinIndex (computed := computed) packing) (List.finRange _)
  have hc := buildRuntimeCorridorJoinClasses_length p (runtimeJoinIndex (computed := computed) packing) cuts hcuts
  have ha := buildRuntimeAlignedJoinEvents_length p prelude
    (fun v => mapping.val (Fin.castAdd packing.inverse.size v)) hmst hlarge
  change theta.val.length ≤ _ at ht
  change corridors.val.length = _ at hc
  change aligned.val.length ≤ _ at ha
  simp only [List.length_finRange] at ht
  unfold buildRuntimeGlobalJoinEvents
  simp only [Comp.bind_val',appendClassifiedEvents_val,List.length_append,relabelClassifiedEvents_length]
  change theta.val.length+corridors.val.length+aligned.val.length ≤ _
  omega

theorem buildRuntimeGlobalJoinEvents_cost :
    (buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal).cost ≤
      7*computed.prepared.partition.size+
      (123+64*(Nat.clog 2 (26*L G.n+2)+1))*computed.prepared.packing.arrays.inverse.size+
      (20*treeQueryOverhead+72+32*(Nat.clog 2 (26*L G.n+2)+1))*cuts.length+
      7*packing.inverse.size := by
  let mapping := buildRuntimeJoinEndpointMap (a := packing.inverse.size) terminal
  let theta := buildRuntimeThetaJoinClasses p hmst hlarge (runtimeJoinIndex (computed := computed) packing) (List.finRange _)
  let corridors := buildRuntimeCorridorJoinClasses p (runtimeJoinIndex (computed := computed) packing) cuts hcuts
  let first := appendClassifiedEvents theta.val corridors.val
  let contracted := relabelClassifiedEvents mapping.val first.val
  let aligned := buildRuntimeAlignedJoinEvents p prelude
    (fun v => mapping.val (Fin.castAdd packing.inverse.size v)) hmst hlarge
  have hm := buildRuntimeJoinEndpointMap_cost (a := packing.inverse.size) terminal
  have ht := buildRuntimeThetaJoinClasses_cost p hmst hlarge (runtimeJoinIndex (computed := computed) packing) (List.finRange _)
  have htl := buildRuntimeThetaJoinClasses_length p hmst hlarge (runtimeJoinIndex (computed := computed) packing) (List.finRange _)
  have hc := buildRuntimeCorridorJoinClasses_cost p (runtimeJoinIndex (computed := computed) packing) cuts hcuts
  have hcl := buildRuntimeCorridorJoinClasses_length p (runtimeJoinIndex (computed := computed) packing) cuts hcuts
  have ha := buildRuntimeAlignedJoinEvents_cost p prelude
    (fun v => mapping.val (Fin.castAdd packing.inverse.size v)) hmst hlarge
  have hf : first.cost=2*theta.val.length := appendClassifiedEvents_cost _ _
  have hfl : first.val.length=theta.val.length+corridors.val.length := by
    simp only [first,appendClassifiedEvents_val,List.length_append]
  have hr : contracted.cost=13*first.val.length := relabelClassifiedEvents_cost _ _
  have hrl : contracted.val.length=first.val.length := relabelClassifiedEvents_length _ _
  have hlast : (appendClassifiedEvents contracted.val aligned.val).cost=2*contracted.val.length :=
    appendClassifiedEvents_cost _ _
  change mapping.cost ≤ _ at hm
  change theta.cost ≤ _ at ht
  change theta.val.length ≤ _ at htl
  change corridors.cost ≤ _ at hc
  change corridors.val.length = _ at hcl
  change aligned.cost ≤ _ at ha
  simp only [List.length_finRange] at ht htl
  unfold buildRuntimeGlobalJoinEvents
  simp only [Comp.bind_cost',←Nat.add_assoc]
  change mapping.cost+theta.cost+corridors.cost+first.cost+contracted.cost+aligned.cost+
    (appendClassifiedEvents contracted.val aligned.val).cost ≤ _
  rw [hf,hr,hlast,hrl,hfl]
  nlinarith

 theorem buildRuntimeGlobalJoinForest_cost
    (hk : 1≤computed.prepared.packing.arrays.inverse.size+packing.inverse.size) :
    (buildRuntimeGlobalJoinForest p prelude packing cuts hcuts hmst hlarge terminal).cost ≤
      (buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal).cost+
      2*p.grid.grid.len+119*(2*computed.prepared.packing.arrays.inverse.size+cuts.length)+
      3*(computed.prepared.packing.arrays.inverse.size+packing.inverse.size)*
        ufB1 (computed.prepared.packing.arrays.inverse.size+packing.inverse.size)+
      40*(computed.prepared.packing.arrays.inverse.size+packing.inverse.size)+1+
      1100*treeQueryOverhead*(computed.prepared.packing.arrays.inverse.size+packing.inverse.size+
        (2*computed.prepared.packing.arrays.inverse.size+cuts.length)+1) := by
  let events := buildRuntimeGlobalJoinEvents p prelude packing cuts hcuts hmst hlarge terminal
  have hf := buildClassedJoinForest_cost events.val hk
  have hl := buildRuntimeGlobalJoinEvents_length p prelude packing cuts hcuts hmst hlarge terminal
  change events.val.length ≤ _ at hl
  have hmul := Nat.mul_le_mul_left (1100*treeQueryOverhead) hl
  unfold buildRuntimeGlobalJoinForest
  rw [Comp.bind_cost']
  change events.cost+(buildClassedJoinForest events.val).cost ≤ _
  nlinarith

end SSSP.Local
