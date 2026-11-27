import SSSP.Auxiliary.StoredAtomMaterialization
import SSSP.Primitives.StoredGraphHeaders
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
namespace AtomGraphArrays
variable {c : Fin (auxGraph D cert).n} (arrays : AtomGraphArrays (D := D) (cert := cert) c)
noncomputable def edgeBackedTemplate : Multigraph := by
 let src := fun i=>(arrays.lookup i).1
 let dst := fun i=>(arrays.lookup i).2.1
 let weight := fun i=>(arrays.lookup i).2.2
 have hu : src=(atomSubgraph D cert c).u := funext (fun i=>congrArg Prod.fst (arrays.lookup_eq i))
 have hv : dst=(atomSubgraph D cert c).v := funext (fun i=>congrArg (fun x=>x.2.1) (arrays.lookup_eq i))
 have hw : weight=(atomSubgraph D cert c).w := funext (fun i=>congrArg (fun x=>x.2.2) (arrays.lookup_eq i))
 let graph : Multigraph := {
 n := (atomSubgraph D cert c).n
 m := (atomSubgraph D cert c).m
 u := src
 v := dst
 w := weight
 w_nonneg := by rw [hw]; exact (atomSubgraph D cert c).w_nonneg
 adj := (atomSubgraph D cert c).adj
 adj_mem := by rw [hu,hv]; exact (atomSubgraph D cert c).adj_mem
 adj_nodup := (atomSubgraph D cert c).adj_nodup
 adj_sum_len := (atomSubgraph D cert c).adj_sum_len
 }
 exact graph

theorem edgeBackedTemplate_eq : arrays.edgeBackedTemplate=atomSubgraph D cert c := by
 have hu : (fun i=>(arrays.lookup i).1)=(atomSubgraph D cert c).u := funext (fun i=>congrArg Prod.fst (arrays.lookup_eq i))
 have hv : (fun i=>(arrays.lookup i).2.1)=(atomSubgraph D cert c).v := funext (fun i=>congrArg (fun x=>x.2.1) (arrays.lookup_eq i))
 have hw : (fun i=>(arrays.lookup i).2.2)=(atomSubgraph D cert c).w := funext (fun i=>congrArg (fun x=>x.2.2) (arrays.lookup_eq i))
 unfold edgeBackedTemplate
 simp only [hu,hv,hw]

noncomputable def buildRetainedGraph
 (inverse : Array (Fin (auxGraph D cert).n))
 (hs : inverse.toList=atomVertList D cert c) :
 Comp {graph : Multigraph // graph=atomSubgraph D cert c} := by
 have hn : inverse.size=(atomSubgraph D cert c).n := by
   have h:=congrArg List.length hs
   change inverse.size=(atomVertList D cert c).length
   simpa only [Array.length_toList] using h
 let actual := graphWithHeaders arrays.edgeBackedTemplate inverse.size arrays.edges.size hn arrays.size_eq
 have he : actual=atomSubgraph D cert c :=
   (graphWithHeaders_eq arrays.edgeBackedTemplate inverse.size arrays.edges.size hn arrays.size_eq).trans arrays.edgeBackedTemplate_eq
 have ha : ∀z, actual.adj z=(List.finRange actual.m).filter (fun e=>decide (actual.u e=z ∨ actual.v e=z)) := by
   rw [he]
   intro z
   simp only [atomSubgraph]
   apply List.filter_congr
   intro e he
   apply decide_eq_decide.mpr
   constructor
   · rintro (h|h)
     · exact Or.inl (Fin.ext h)
     · exact Or.inr (Fin.ext h)
   · rintro (h|h)
     · exact Or.inl (congrArg Fin.val h)
     · exact Or.inr (congrArg Fin.val h)
 let run := prepareAdjacency actual ha
 exact ⟨⟨run.val.val,run.val.property.trans he⟩,run.trace⟩

theorem buildRetainedGraph_cost
 (inverse : Array (Fin (auxGraph D cert).n))
 (hs : inverse.toList=atomVertList D cert c) :
 (arrays.buildRetainedGraph inverse hs).cost ≤ inverse.size+7*arrays.edges.size := by
 unfold buildRetainedGraph
 change (buildIncidences _ _ (List.finRange arrays.edges.size)).cost ≤ _
 apply le_trans (buildIncidences_cost _ _ (List.finRange arrays.edges.size))
 simp only [List.length_finRange]
 exact le_rfl
end AtomGraphArrays
variable (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (buckets : AtomEdgeBuckets C)
 (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
 (weight : Fin (auxGraph D cert).m → ℝ)
 (source_eq : ∀e,source e=(auxGraph D cert).u e)
 (target_eq : ∀e,target e=(auxGraph D cert).v e)
 (weight_eq : ∀e,weight e=(auxGraph D cert).w e)

noncomputable def buildStoredAtomGraphArrays (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) : Comp (AtomGraphArrays (D := D) (cert := cert) c) :=
 Comp.bind (Comp.emit .arrayRead
   (⟨buckets.edges c,buckets.exact c hc⟩ : {es : List (Fin (auxGraph D cert).m) // es=atomEdgeListOf D cert c})) fun input =>
 let es : List {e : Fin (auxGraph D cert).m // e∈atomEdgeListOf D cert c} :=
   input.val.attach.map (fun e=>⟨e.val,by exact (congrArg (fun vs : List (Fin (auxGraph D cert).m)=>e.val∈vs) input.property).mp e.property⟩)
 let run := materializeStoredAtomEdges C packed source target weight source_eq target_eq weight_eq c hc es #[]
 have he : es.map (canonicalAtomEdge c)=(atomEdgeListOf D cert c).attach.map (canonicalAtomEdge c) := by
   rcases input with ⟨vs,he⟩
   cases he
   simp only [es,List.map_map]
   rfl
 {val := ⟨run.val,by
   have h := materializeStoredAtomEdges_val C packed source target weight source_eq target_eq weight_eq c hc es #[]
   simp only [Array.toList_empty,List.nil_append] at h
   exact h.trans he⟩,
  trace := run.trace}

theorem buildStoredAtomGraphArrays_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 (buildStoredAtomGraphArrays C packed buckets source target weight source_eq target_eq weight_eq c hc).cost = 1+8*(atomSubgraph D cert c).m := by
 let input : {es : List (Fin (auxGraph D cert).m) // es=atomEdgeListOf D cert c} :=
   ⟨buckets.edges c,buckets.exact c hc⟩
 let es : List {e : Fin (auxGraph D cert).m // e∈atomEdgeListOf D cert c} :=
   input.val.attach.map (fun e=>⟨e.val,
     (congrArg (fun vs : List (Fin (auxGraph D cert).m)=>e.val∈vs) input.property).mp e.property⟩)
 unfold buildStoredAtomGraphArrays
 rw [Comp.bind_cost']
 change 1+(materializeStoredAtomEdges C packed source target weight source_eq target_eq weight_eq c hc es #[]).cost = _
 rw [materializeStoredAtomEdges_cost]
 have hl : es.length=(atomEdgeListOf D cert c).length := by
   simp only [es,List.length_map,List.length_attach]
   exact congrArg List.length input.property
 rw [hl]
 rfl


noncomputable def buildStoredActualAtomGraph (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (inverse : Array (Fin (auxGraph D cert).n))
 (hs : inverse.toList=atomVertList D cert c) :
 Comp {graph : Multigraph // graph=atomSubgraph D cert c} :=
 Comp.bind (buildStoredAtomGraphArrays C packed buckets source target weight source_eq target_eq weight_eq c hc)
   fun arrays=>arrays.buildRetainedGraph inverse hs

theorem buildStoredActualAtomGraph_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c) :
 (buildStoredActualAtomGraph C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs).cost ≤
 (atomSubgraph D cert c).n+15*(atomSubgraph D cert c).m+1 := by
 have ha:=buildStoredAtomGraphArrays_cost C packed buckets source target weight source_eq target_eq weight_eq c hc
 have hg:=((buildStoredAtomGraphArrays C packed buckets source target weight source_eq target_eq weight_eq c hc).val).buildRetainedGraph_cost inverse hs
 have hn : inverse.size=(atomSubgraph D cert c).n := by
   change inverse.size=(atomVertList D cert c).length
   simpa only [Array.length_toList] using congrArg List.length hs
 rw [hn,AtomGraphArrays.size_eq] at hg
 unfold buildStoredActualAtomGraph
 rw [Comp.bind_cost']
 omega
end SSSP.Auxiliary
