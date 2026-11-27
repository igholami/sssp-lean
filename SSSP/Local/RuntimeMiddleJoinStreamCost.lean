import SSSP.Local.RuntimeMiddleJoinStream

/-! Linear-size selected MST streams and the actual middle classification
trace give a sharp block-stream cost without an inserted operation budget. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
attribute [local irreducible] runtimeSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
    (hlarge : 2*(L G.n)^4<G.n)

 theorem runtimeSelectedBlock_length_le (B : Fin computed.prepared.partition.size) :
    (computed.trees B).selected.length≤(computed.trees B).block.graph.n := by
  have hl : (computed.trees B).selected.length=(computed.trees B).block.tree.edges.card := by
    rw [←(computed.trees B).selected_spec,List.toFinset_card_of_nodup (computed.trees B).selected_nodup]
  have hn : 1≤(computed.trees B).block.graph.n := by have h:=(computed.trees B).block.root.isLt;omega
  have hc := (computed.trees B).block.tree.card_edges hn
  omega

 theorem runtimeSelectedBlock_length_sum_le :
    ((List.finRange computed.prepared.partition.size).map (fun B =>(computed.trees B).selected.length)).sum≤
      computed.prepared.packing.arrays.inverse.size := by
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  calc
    _ ≤∑B : Fin computed.prepared.partition.size,(computed.trees B).block.graph.n := by
      apply Finset.sum_le_sum
      intro B _
      exact runtimeSelectedBlock_length_le B
    _ =_ := runtimeBlockGraph_sizes_sum (computed:=computed)

 theorem RuntimeMiddleJoinStream.events_length_le (out : RuntimeMiddleJoinStream p prelude hlarge) :
    out.events.length≤computed.prepared.packing.arrays.inverse.size := by
  rw [out.events_eq,List.length_flatMap]
  have h : ∀blocks : List (Fin computed.prepared.partition.size),
      (blocks.map (fun B =>(out.cache B).length)).sum≤
        (blocks.map (fun B =>(computed.trees B).selected.length)).sum := by
    intro blocks
    induction blocks with
    | nil =>rfl
    | cons B rest ih =>
      have hb := buildRuntimeMiddleBlockEvents_length p prelude hlarge B
      rw [←out.cache_eq B] at hb
      simp only [List.map_cons,List.sum_cons]
      omega
  exact (h _).trans runtimeSelectedBlock_length_sum_le

 theorem buildRuntimeMiddleJoinStream_cost :
    (buildRuntimeMiddleJoinStream p prelude hlarge).cost≤8*computed.prepared.partition.size+
      (58+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*computed.prepared.packing.arrays.inverse.size := by
  let blocks := List.finRange computed.prepared.partition.size
  let cache := buildDependentTable (buildRuntimeMiddleBlockEvents p prelude hlarge)
  have hblocks : ∀bs : List (Fin computed.prepared.partition.size),
      (bs.map (fun B =>(buildRuntimeMiddleBlockEvents p prelude hlarge B).cost)).sum≤
        5*bs.length+(56+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*
          (bs.map (fun B =>(computed.trees B).selected.length)).sum := by
    intro bs
    induction bs with
    | nil =>rfl
    | cons B rest ih =>
      have h := buildRuntimeMiddleBlockEvents_cost p prelude hlarge B
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have hlengths : ∀bs : List (Fin computed.prepared.partition.size),
      (bs.map (fun B =>(cache.val B).length)).sum≤
        (bs.map (fun B =>(computed.trees B).selected.length)).sum := by
    intro bs
    induction bs with
    | nil =>rfl
    | cons B rest ih =>
      have h := buildRuntimeMiddleBlockEvents_length p prelude hlarge B
      have he : cache.val B=(buildRuntimeMiddleBlockEvents p prelude hlarge B).val :=buildDependentTable_val _ B
      rw [←he] at h
      simp only [List.map_cons,List.sum_cons]
      omega
  have hc : cache.cost≤7*computed.prepared.partition.size+
      (56+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1))*
        (blocks.map (fun B =>(computed.trees B).selected.length)).sum := by
    have h := hblocks blocks
    simp only [blocks,List.length_finRange] at h
    change (buildDependentTable _).cost≤_
    rw [buildDependentTable_cost]
    dsimp only [blocks]
    omega
  have ha := readRuntimeMiddleJoinCache_cost p prelude cache.val blocks
  have hl := hlengths blocks
  have hs := runtimeSelectedBlock_length_sum_le (computed:=computed)
  have hm := Nat.mul_le_mul_left (56+32*(Nat.clog 2 (runtimeSeparateSteps G T data+3)+1)) hs
  simp only [blocks,List.length_finRange] at ha
  unfold buildRuntimeMiddleJoinStream
  simp only [Comp.cost,List.length_append]
  change cache.cost+(readRuntimeMiddleJoinCache p prelude cache.val blocks).cost≤_
  dsimp only [blocks] at *
  nlinarith

end SSSP.Local
