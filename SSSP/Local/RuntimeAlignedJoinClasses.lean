import SSSP.Local.RuntimeAlignedNameBounds
import SSSP.Local.WindowClassifiedEvents

/-! Classify actual significant aligned-block edges in their retained narrow
name window. Endpoints are read through the caller's materialized contraction
map; original weights, integer classes and rounded heights are retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
  {k : ℕ} (endpoint : Fin computed.prepared.packing.arrays.inverse.size → Fin k)

noncomputable def classifyRuntimeAlignedJoin (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (source : RuntimeMiddleJoinSource p prelude B) : Comp (ClassifiedJoinRecord p.grid.grid k) := by
  let fields := Comp.emitN .arrayRead 4 source
  let sourceId := Comp.emit .arrayRead (endpoint fields.val.source)
  let targetId := Comp.emit .arrayRead (endpoint fields.val.target)
  have support := p.aligned_significant_support hmst hlarge prelude B i hclass record name key hname source
  let classified := classifyCachedFramedWeight p.catalogue p.grid.grid (26*L G.n)
    p.grid.frames name support.choose fields.val.weight support.choose_spec
  let lower := Comp.emit .arrayRead (p.grid.grid.base classified.val.val)
  let out : ClassifiedJoinRecord p.grid.grid k := {
    original := (sourceId.val,targetId.val,fields.val.weight)
    classID := classified.val.val
    lower := lower.val
    lower_eq := rfl
    lower_le := classified.val.property.1
    upper_lt := classified.val.property.2 }
  let stored := Comp.emitN .arrayWrite 5 out
  exact ⟨stored.val,fields.trace++sourceId.trace++targetId.trace++classified.trace++lower.trace++stored.trace⟩

@[simp] theorem classifyRuntimeAlignedJoin_original (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (source : RuntimeMiddleJoinSource p prelude B) :
    (classifyRuntimeAlignedJoin p prelude endpoint hmst hlarge B i hclass record name key hname source).val.original =
      (endpoint source.source,endpoint source.target,source.weight) := rfl

 theorem classifyRuntimeAlignedJoin_cost (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (source : RuntimeMiddleJoinSource p prelude B) :
    (classifyRuntimeAlignedJoin p prelude endpoint hmst hlarge B i hclass record name key hname source).cost ≤
      37+32*(Nat.clog 2 (26*L G.n+2)+1) := by
  have support := p.aligned_significant_support hmst hlarge prelude B i hclass record name key hname source
  have hc := classifyCachedFramedWeight_cost p.catalogue p.grid.grid (26*L G.n)
    p.grid.frames name support.choose source.weight support.choose_spec
  unfold classifyRuntimeAlignedJoin
  simp only [Comp.cost,List.length_append,Comp.emitN,Comp.emit,List.length_replicate,List.length_cons,List.length_nil]
  change 4+1+1+(classifyCachedFramedWeight p.catalogue p.grid.grid (26*L G.n)
    p.grid.frames name support.choose source.weight support.choose_spec).cost+1+5 ≤ _
  omega

end SSSP.Local
