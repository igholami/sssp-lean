import SSSP.Outer.StoredAugmentedGraphWalks
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

noncomputable def buildStoredOuterNativeEntries :
    Comp {entry : Fin G.n→Fin data.size //∀v,entry v=data.index (.ord ((outerRadialParams D cert hmst).inNativeState v))} :=
  let cache:=buildDependentTable (fun v : Fin G.n=>data.readOrdinary v .inNative rfl)
  {val:=⟨fun v=>(cache.val v).val,fun v=>(cache.val v).property⟩,trace:=cache.trace}

theorem buildStoredOuterNativeEntries_cost : (buildStoredOuterNativeEntries data).cost=7*G.n := by
  change (buildDependentTable (fun v : Fin G.n=>data.readOrdinary v .inNative rfl)).cost=_
  rw [buildDependentTable_cost]
  have hs : ∀vs : List (Fin G.n),(vs.map (fun v=>(data.readOrdinary v .inNative rfl).cost)).sum=5*vs.length := by
    intro vs
    induction vs with
    | nil=>rfl
    | cons v rest ih=>
      have hc:=data.readOrdinary_cost v .inNative rfl
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  rw [hs,List.length_finRange]
  omega

structure StoredOuterRadialGraph where
  state : StoredAugmentedStateGraph data
  nativeEntry : Fin G.n→Fin data.size
  native_eq : ∀v,nativeEntry v=data.index (.ord ((outerRadialParams D cert hmst).inNativeState v))

variable {data}

theorem StoredOuterRadialGraph.native_projection (output : StoredOuterRadialGraph data) (v : Fin G.n) :
    output.state.graph.proj (output.nativeEntry v)=v := by
  change output.state.physical (output.nativeEntry v)=v
  rw [output.native_eq,output.state.physical_eq,Equiv.symm_apply_apply]
  rfl

theorem StoredOuterRadialGraph.geodesic_realized (output : StoredOuterRadialGraph data)
    (s t : Fin G.n) (p : G.toMultigraph.Walk s t) (hgeo : ∀q : G.toMultigraph.Walk s t,p.len≤q.len) :
    ∃y : Fin output.state.graph.N,output.state.graph.proj y=t ∧
      ∃q : output.state.graph.Walk (output.nativeEntry s) y,q.len=p.len := by
  rw [output.native_eq]
  exact output.state.geodesic_realized s t p hgeo

noncomputable def buildStoredOuterRadialGraph
    (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (state : Comp (StoredAugmentedStateGraph data)) : Comp (StoredOuterRadialGraph data) :=
  Comp.bind state fun state=>
    let native:=buildStoredOuterNativeEntries data
    {val:=⟨state,native.val.val,native.val.property⟩,trace:=native.trace}

 theorem buildStoredOuterRadialGraph_cost
    (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (state : Comp (StoredAugmentedStateGraph data)) :
    (buildStoredOuterRadialGraph input data state).cost=state.cost+7*G.n := by
  unfold buildStoredOuterRadialGraph
  rw [Comp.bind_cost']
  change state.cost+(buildStoredOuterNativeEntries data).cost=state.cost+7*G.n
  exact congrArg (fun cost=>state.cost+cost) (buildStoredOuterNativeEntries_cost data)

noncomputable def computeStoredOuterRadialGraph
    {tables : AuxEdgeTables D cert} (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (edges : StoredPrunedIncidences D cert tables) (tree : StoredOwnerTreeData D)
    (index : StoredPrunedEdgeIndex D cert) : Comp (StoredOuterRadialGraph data) :=
  buildStoredOuterRadialGraph input data (computeStoredAugmentedStateGraph input data edges tree index)

 theorem computeStoredOuterRadialGraph_cost
    {tables : AuxEdgeTables D cert} (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
    (data : StoredAugmentedStatePacking D cert hmst input.packing)
    (edges : StoredPrunedIncidences D cert tables) (tree : StoredOwnerTreeData D)
    (index : StoredPrunedEdgeIndex D cert) :
    (computeStoredOuterRadialGraph input data edges tree index).cost≤29*input.arcs.length+276*G.n := by
  have hs:=computeStoredAugmentedStateGraph_cost input data edges tree index
  rw [computeStoredOuterRadialGraph,buildStoredOuterRadialGraph_cost]
  omega
end SSSP.Outer
