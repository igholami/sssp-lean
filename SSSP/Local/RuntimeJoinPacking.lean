import SSSP.Local.RuntimeNamedSupportPrelude
import SSSP.Local.LocalJoinEvents
import SSSP.Primitives.PackedVertexEquiv
import SSSP.Primitives.DependentTableValues

/-! Join-graph numbering comes from actual packed states and the retained pivot
list. The equivalence is a view of those arrays. Endpoint contraction is a
separate materialized numeric table, preserving the auxiliary pivot IDs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
section RetainedJoinPacking
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  {n : ℕ} (states : StateVertex (localRadialParams G T D) ≃ Fin n)
  (pivots : List (Fin G.n)) (hn : pivots.Nodup) (hp : ∀v,v∈pivots ↔ v∈D.A)

 def pivotListEquiv : {v : Fin G.n //v∈D.A} ≃ {v : Fin G.n //v∈pivots} where
  toFun := fun v=>⟨v.val,(hp v.val).mpr v.property⟩
  invFun := fun v=>⟨v.val,(hp v.val).mp v.property⟩
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

structure RuntimeJoinPacking where
  pivotArrays : PackedVertexData pivots
  index : JoinVertex G T D ≃ Fin (n+pivotArrays.inverse.size)
  index_eq : index=(Equiv.sumCongr states
    ((pivotListEquiv G T D pivots hp).trans (pivotArrays.equivSubtype hn))).trans finSumFinEquiv

 def buildRuntimeJoinPacking : Comp (RuntimeJoinPacking G T D states pivots hn hp) :=
  let arrays := packVertices pivots hn
  ⟨{
    pivotArrays := arrays.val
    index := (Equiv.sumCongr states ((pivotListEquiv G T D pivots hp).trans
      (arrays.val.equivSubtype hn))).trans finSumFinEquiv
    index_eq := rfl
  },arrays.trace⟩

 theorem buildRuntimeJoinPacking_cost :
    (buildRuntimeJoinPacking G T D states pivots hn hp).cost=2*G.n+4*pivots.length :=
  packVertices_cost pivots hn


end RetainedJoinPacking

variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

noncomputable def buildRuntimeJoinPivots
    (owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :
    Comp (PackedVertexData owners.pivotVertices) := packVertices owners.pivotVertices owners.pivotVertices_nodup

 theorem buildRuntimeJoinPivots_cost : (buildRuntimeJoinPivots data).cost ≤ 6*G.n := by
  have hl : data.pivotVertices.length ≤ G.n := by
    change data.pivotVertices.length ≤ (reducedGraph G T).n
    simpa only [Fintype.card_fin] using data.pivotVertices_nodup.length_le_card
  rw [buildRuntimeJoinPivots,packVertices_cost]
  change 2*G.n+4*data.pivotVertices.length ≤ _
  omega

noncomputable def runtimeJoinIndex (packing : PackedVertexData data.pivotVertices) :
    JoinVertex G T data.decomp ≃ Fin (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) := by
  let pivots : {v : Fin (reducedGraph G T).n //v∈data.decomp.A} ≃
      {v : Fin (reducedGraph G T).n //v∈data.pivotVertices} := {
    toFun := fun v => ⟨v.val,(data.pivotVertices_mem v.val).mpr v.property⟩
    invFun := fun v => ⟨v.val,(data.pivotVertices_mem v.val).mp v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Equiv.sumCongr computed.prepared.packing.index
    (pivots.trans (packing.equivSubtype data.pivotVertices_nodup))).trans finSumFinEquiv

@[simp] theorem runtimeJoinIndex_state (packing : PackedVertexData data.pivotVertices)
    (state : StateVertex (localRadialParams G T data.decomp)) :
    runtimeJoinIndex (computed := computed) packing (.inl state)=
      Fin.castAdd packing.inverse.size (computed.prepared.packing.index state) := rfl

@[simp] theorem runtimeJoinIndex_pivot (packing : PackedVertexData data.pivotVertices)
    (pivot : {v : Fin (reducedGraph G T).n //v∈data.decomp.A}) :
    runtimeJoinIndex (computed := computed) packing (.inr pivot)=
      Fin.natAdd computed.prepared.packing.arrays.inverse.size
        (packing.identifier pivot.val ((data.pivotVertices_mem pivot.val).mpr pivot.property)) := rfl

noncomputable def readRuntimeJoinEndpoint {n a : ℕ} (terminal : Fin n → Fin n)
    (vertex : Fin (n+a)) : Comp (Fin (n+a)) := by
  let test := Comp.emit .wordCmp (decide (vertex.val<n))
  let branch := Comp.emit .branch test.val
  let run : Comp (Fin (n+a)) := if take : branch.val=true then by
      have hv : vertex.val<n := of_decide_eq_true take
      exact Comp.bind (Comp.emit .arrayRead (terminal ⟨vertex.val,hv⟩)) fun value =>
        Comp.emit .wordAdd (Fin.castAdd a value)
    else Comp.pure vertex
  let stored := Comp.emit .arrayWrite run.val
  exact ⟨stored.val,test.trace++branch.trace++run.trace++stored.trace⟩

noncomputable def runtimeJoinEndpoint {n a : ℕ} (terminal : Fin n → Fin n) (vertex : Fin (n+a)) : Fin (n+a) :=
  if hv : vertex.val<n then Fin.castAdd a (terminal ⟨vertex.val,hv⟩) else vertex

@[simp] theorem readRuntimeJoinEndpoint_val {n a : ℕ} (terminal : Fin n → Fin n) (vertex : Fin (n+a)) :
    (readRuntimeJoinEndpoint terminal vertex).val=runtimeJoinEndpoint terminal vertex := by
  unfold readRuntimeJoinEndpoint runtimeJoinEndpoint
  simp only [Comp.emit_val,Comp.bind_val',Comp.pure_val,decide_eq_true_eq]
  split <;> rfl

 theorem readRuntimeJoinEndpoint_cost {n a : ℕ} (terminal : Fin n → Fin n) (vertex : Fin (n+a)) :
    (readRuntimeJoinEndpoint terminal vertex).cost ≤ 5 := by
  unfold readRuntimeJoinEndpoint
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · simp only [Comp.bind_trace',Comp.emit,List.length_append,List.length_cons,List.length_nil]
    norm_num
  · change 1+1+0+1 ≤ 5
    decide

noncomputable def buildRuntimeJoinEndpointMap {n a : ℕ} (terminal : Fin n → Fin n) :
    Comp (Fin (n+a) → Fin (n+a)) := buildDependentTable (readRuntimeJoinEndpoint terminal)

@[simp] theorem buildRuntimeJoinEndpointMap_val {n a : ℕ} (terminal : Fin n → Fin n) (vertex : Fin (n+a)) :
    (buildRuntimeJoinEndpointMap terminal).val vertex=runtimeJoinEndpoint terminal vertex := by
  rw [buildRuntimeJoinEndpointMap,buildDependentTable_val,readRuntimeJoinEndpoint_val]

 theorem buildRuntimeJoinEndpointMap_cost {n a : ℕ} (terminal : Fin n → Fin n) :
    (buildRuntimeJoinEndpointMap (a := a) terminal).cost ≤ 7*(n+a) := by
  rw [buildRuntimeJoinEndpointMap,buildDependentTable_cost]
  have h : ∀vertices : List (Fin (n+a)),
      (vertices.map (fun vertex => (readRuntimeJoinEndpoint terminal vertex).cost)).sum ≤ 5*vertices.length := by
    intro vertices
    induction vertices with
    | nil => rfl
    | cons vertex rest ih =>
      have hc := readRuntimeJoinEndpoint_cost terminal vertex
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have hh := h (List.finRange (n+a))
  simp only [List.length_finRange] at hh
  omega

end SSSP.Local
