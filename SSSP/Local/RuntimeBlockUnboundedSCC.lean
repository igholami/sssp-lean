import SSSP.Local.RuntimeBlockThresholdSCC

/-! Any two actual packed states in one runtime block are strongly connected
when all finite arc lengths are allowed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

 theorem runtimeBlock_allSCC (hmst : T.IsMST) (B : Fin computed.prepared.partition.size)
    (u v : Fin (computed.trees B).block.graph.n) :
    DirThresholdSCC G T data.decomp (fun _ =>True)
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed u))
      (computed.prepared.packing.index.symm ((computed.trees B).block.embed v)) := by
  let W := ∑e∈(computed.trees B).block.tree.edges,(computed.trees B).block.graph.w e
  have hW : 0≤W := Finset.sum_nonneg (fun e _ =>(computed.trees B).block.graph.w_nonneg e)
  have hbound : ∀e∈(computed.trees B).block.tree.edges,(computed.trees B).block.graph.w e≤W := by
    intro e he
    exact Finset.single_le_sum (fun e _ =>(computed.trees B).block.graph.w_nonneg e) he
  obtain ⟨⟨forward,_⟩,⟨backward,_⟩⟩ := runtimeBlock_thresholdSCC hmst B W hW hbound u v
  exact ⟨⟨forward,True.intro⟩,⟨backward,True.intro⟩⟩

 theorem runtimeBlock_allSCC_packed (hmst : T.IsMST)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hb : computed.prepared.partition.stateBlock u=computed.prepared.partition.stateBlock v) :
    DirThresholdSCC G T data.decomp (fun _ =>True)
      (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v) := by
  let B := computed.prepared.partition.stateBlock u
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp rfl
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hb.symm
  have hc := runtimeBlock_allSCC hmst B i j
  simpa only [hi,hj] using hc

end SSSP.Local
