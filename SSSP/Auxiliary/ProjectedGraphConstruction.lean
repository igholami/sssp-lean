import SSSP.Auxiliary.ProjectedPivotPacking
import SSSP.Primitives.StoredGraphHeaders
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ} (D : OwnerDecomp G T b)

structure ProjectedEdgeRecord where
  original : Fin G.m
  source : Fin D.A.card
  target : Fin D.A.card
  weight : ℝ

noncomputable def readProjectedOriginal (pivots : ProjectedPivotPacking D)
    (e : Fin G.m) : Comp (ProjectedEdgeRecord D) :=
  Comp.bind (Comp.emitN .arrayRead 3 (G.u e,G.v e,G.w e)) fun fields =>
  Comp.bind (Comp.emitN .arrayRead 2
    (⟨(D.owner fields.1,D.owner fields.2.1),D.owner_mem_A fields.1,D.owner_mem_A fields.2.1⟩ :
      {owners : Fin G.n × Fin G.n // owners.1∈D.A ∧owners.2∈D.A})) fun owners =>
  Comp.bind (Comp.emitN .arrayRead 2
    (pivots.identifier owners.val.1 owners.property.1,
     pivots.identifier owners.val.2 owners.property.2)) fun ends =>
  Comp.bind (Comp.emitN .arrayRead 2 (D.R fields.1,D.R fields.2.1)) fun radii =>
  Comp.bind (Comp.realAdd radii.1 fields.2.2) fun initial =>
  Comp.bind (Comp.realAdd initial radii.2) fun weight =>
    Comp.pure {original := e,source := ends.1,target := ends.2,weight := weight}

theorem readProjectedOriginal_val (pivots : ProjectedPivotPacking D) (e : Fin G.m) :
    (readProjectedOriginal D pivots e).val =
      {original := e,source := ownerIdx D (G.u e),target := ownerIdx D (G.v e),weight := projWeight D e} := by
  simp only [readProjectedOriginal,Comp.bind_val',Comp.emitN_val,Comp.realAdd_val,
    Comp.pure_val,ProjectedPivotPacking.identifier_eq,ownerIdx,projWeight]

theorem readProjectedOriginal_cost (pivots : ProjectedPivotPacking D) (e : Fin G.m) :
    (readProjectedOriginal D pivots e).cost=11 := by
  simp only [readProjectedOriginal,Comp.bind_cost',Comp.emitN_cost,Comp.realAdd_cost,Comp.pure_cost]

noncomputable def appendProjectedEdges (pivots : ProjectedPivotPacking D) :
    List (Fin G.m)→Array (ProjectedEdgeRecord D)→Comp (Array (ProjectedEdgeRecord D))
  | [],out => Comp.pure out
  | e::es,out => Comp.bind (readProjectedOriginal D pivots e) fun edge =>
    Comp.bind (Comp.emitN .arrayWrite 4 (out.push edge)) fun next =>
      appendProjectedEdges pivots es next

theorem appendProjectedEdges_val (pivots : ProjectedPivotPacking D) (es : List (Fin G.m))
    (out : Array (ProjectedEdgeRecord D)) :
    (appendProjectedEdges D pivots es out).val.toList = out.toList++es.map (fun e =>
      {original := e,source := ownerIdx D (G.u e),target := ownerIdx D (G.v e),weight := projWeight D e}) := by
  induction es generalizing out with
  | nil => simp [appendProjectedEdges]
  | cons e es ih => simp [appendProjectedEdges,Comp.bind_val',Comp.emitN_val,readProjectedOriginal_val,ih,List.append_assoc]

theorem appendProjectedEdges_cost (pivots : ProjectedPivotPacking D) (es : List (Fin G.m))
    (out : Array (ProjectedEdgeRecord D)) : (appendProjectedEdges D pivots es out).cost=15*es.length := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih => simp only [appendProjectedEdges,Comp.bind_cost',readProjectedOriginal_cost,Comp.emitN_cost,ih,List.length_cons];omega

structure ProjectedEdgeStorage (pivots : ProjectedPivotPacking D) where
  edges : Array (ProjectedEdgeRecord D)
  correct : edges.toList = (interownerEdgeList D).map (fun e =>
    {original := e,source := ownerIdx D (G.u e),target := ownerIdx D (G.v e),weight := projWeight D e})

noncomputable def buildProjectedEdgeStorage (pivots : ProjectedPivotPacking D)
    (interowner : InterownerEdgeArray D) : Comp (ProjectedEdgeStorage D pivots) := by
  let init := Comp.emit .arrayWrite (#[] : Array (ProjectedEdgeRecord D))
  let originalIDs := Comp.bind (Comp.emitN .arrayRead interowner.edges.size interowner.edges.toList)
    (fun rows => Comp.emitN .arrayWrite interowner.edges.size rows)
  let run := appendProjectedEdges D pivots originalIDs.val init.val
  have hr : run.val.toList = (interownerEdgeList D).map (fun e =>
      {original := e,source := ownerIdx D (G.u e),target := ownerIdx D (G.v e),weight := projWeight D e}) := by
    simp only [run,init,originalIDs,Comp.bind_val',Comp.emitN_val,Comp.emit_val,appendProjectedEdges_val,List.nil_append,interowner.correct]
  exact {val := ⟨run.val,hr⟩,trace := init.trace++originalIDs.trace++run.trace}

theorem buildProjectedEdgeStorage_cost (pivots : ProjectedPivotPacking D)
    (interowner : InterownerEdgeArray D) :
    (buildProjectedEdgeStorage D pivots interowner).cost = 1+17*(projectedPivotGraph D).M := by
  simp only [buildProjectedEdgeStorage,Comp.cost,List.length_append]
  change 1+((Comp.bind (Comp.emitN .arrayRead interowner.edges.size interowner.edges.toList)
    (fun rows => Comp.emitN .arrayWrite interowner.edges.size rows)).cost)+
    (appendProjectedEdges D pivots interowner.edges.toList #[]).cost = _
  rw [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_cost,appendProjectedEdges_cost,
    Array.length_toList,interowner.size_eq]
  omega

namespace ProjectedEdgeStorage
variable {D} {pivots : ProjectedPivotPacking D} (data : ProjectedEdgeStorage D pivots)
theorem size_eq : data.edges.size=(projectedPivotGraph D).M := by
  have h := congrArg List.length data.correct
  simpa only [Array.length_toList,List.length_map,projectedPivotGraph] using h

def get (i : Fin (projectedPivotGraph D).M) : ProjectedEdgeRecord D :=
  data.edges[i.val]'(by rw [data.size_eq];exact i.isLt)

theorem get_eq (i : Fin (projectedPivotGraph D).M) : data.get i =
    {original := projOrigEdge D i,source := (projectedPivotGraph D).u i,
      target := (projectedPivotGraph D).v i,weight := (projectedPivotGraph D).a i} := by
  have h := congrArg (fun xs : List (ProjectedEdgeRecord D) => xs[i.val]?) data.correct
  have hi : i.val<data.edges.size := by rw [data.size_eq];exact i.isLt
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi,List.getElem?_map,
    List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

noncomputable def graph : PivotGraph where
  t := D.A.card
  M := (projectedPivotGraph D).M
  u := fun i => (data.get i).source
  v := fun i => (data.get i).target
  a := fun i => (data.get i).weight
  loopless := by intro i; simp only [data.get_eq];exact (projectedPivotGraph D).loopless i
  a_pos := by intro i; simp only [data.get_eq];exact (projectedPivotGraph D).a_pos i

theorem graph_eq : data.graph=projectedPivotGraph D := by
  unfold graph
  simp only [data.get_eq]
  rfl
noncomputable def retainedGraph : PivotGraph :=
  pivotGraphWithHeaders data.graph pivots.packed.inverse.size data.edges.size
    pivots.size_eq data.size_eq

theorem retainedGraph_eq : data.retainedGraph=projectedPivotGraph D := by
  exact (pivotGraphWithHeaders_eq data.graph pivots.packed.inverse.size data.edges.size
    pivots.size_eq data.size_eq).trans data.graph_eq
end ProjectedEdgeStorage

structure ConstructedProjectedGraph where
  pivots : ProjectedPivotPacking D
  interowner : InterownerEdgeArray D
  edges : ProjectedEdgeStorage D pivots

noncomputable def constructProjectedGraph (flags : Fin G.n→Bool)
    (hf : ∀v,flags v=true ↔ v∈D.A) : Comp (ConstructedProjectedGraph D) := by
  let pivots := buildProjectedPivotPacking D flags hf
  let interowner := buildInterownerEdgeArray D D.owner (fun _=>rfl)
  let edges := buildProjectedEdgeStorage D pivots.val interowner.val
  exact {
    val := ⟨pivots.val,interowner.val,edges.val⟩
    trace := pivots.trace++interowner.trace++edges.trace
  }

theorem constructProjectedGraph_cost (flags : Fin G.n→Bool)
    (hf : ∀v,flags v=true ↔ v∈D.A) :
    (constructProjectedGraph D flags hf).cost≤9*G.n+6*G.m+17*(projectedPivotGraph D).M+2 := by
  have hp := buildProjectedPivotPacking_cost D flags hf
  have hi := collectInterownerEdges_cost D.owner (List.finRange G.m) #[]
  have he := buildProjectedEdgeStorage_cost D
    (buildProjectedPivotPacking D flags hf).val
    (buildInterownerEdgeArray D D.owner (fun _=>rfl)).val
  simp only [List.length_finRange] at hi
  simp only [constructProjectedGraph,Comp.cost,List.length_append]
  change (buildProjectedPivotPacking D flags hf).cost+
    (buildInterownerEdgeArray D D.owner (fun _=>rfl)).cost+
    (buildProjectedEdgeStorage D _ _).cost≤_
  rw [he]
  unfold buildInterownerEdgeArray Comp.cost
  rw [List.length_append]
  change (buildProjectedPivotPacking D flags hf).trace.length+
    (1+(collectInterownerEdges D.owner (List.finRange G.m) #[]).cost)+_≤_
  change (buildProjectedPivotPacking D flags hf).trace.length≤_ at hp
  omega
end SSSP.Auxiliary
