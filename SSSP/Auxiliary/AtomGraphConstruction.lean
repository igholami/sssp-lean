import SSSP.Auxiliary.AtomEdgeMaterialization
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
attribute [local irreducible] buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure AtomGraphArrays (c : Fin (auxGraph D cert).n) where
 edges : Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ)
 correct : edges.toList = (atomEdgeListOf D cert c).attach.map (canonicalAtomEdge c)

namespace AtomGraphArrays
variable {c : Fin (auxGraph D cert).n} (arrays : AtomGraphArrays (D := D) (cert := cert) c)

theorem size_eq : arrays.edges.size=(atomSubgraph D cert c).m := by
 have h := congrArg List.length arrays.correct
 change arrays.edges.size=(atomEdgeListOf D cert c).length
 simpa only [Array.length_toList,List.length_map,List.length_attach] using h

noncomputable def lookup (i : Fin (atomSubgraph D cert c).m) :
 Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ :=
 arrays.edges[i.val]'(by rw [arrays.size_eq]; exact i.isLt)

theorem lookup_eq (i : Fin (atomSubgraph D cert c).m) :
 arrays.lookup i=((atomSubgraph D cert c).u i,(atomSubgraph D cert c).v i,(atomSubgraph D cert c).w i) := by
 have h := congrArg (fun xs : List (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ) => xs[i.val]?) arrays.correct
 have hi : i.val < arrays.edges.size := by rw [arrays.size_eq]; exact i.isLt
 rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi] at h
 simp only [List.getElem?_map,List.getElem?_attach,List.getElem?_eq_getElem i.isLt,Option.map_some] at h
 have he := Option.some.inj h
 exact he

noncomputable def buildGraph : Comp {graph : Multigraph // graph=atomSubgraph D cert c} := by
 let src := fun i=>(arrays.lookup i).1
 let dst := fun i=>(arrays.lookup i).2.1
 let weight := fun i=>(arrays.lookup i).2.2
 have hu : src=(atomSubgraph D cert c).u := funext (fun i=>congrArg Prod.fst (arrays.lookup_eq i))
 have hv : dst=(atomSubgraph D cert c).v := funext (fun i=>congrArg (fun x=>x.2.1) (arrays.lookup_eq i))
 have hw : weight=(atomSubgraph D cert c).w := funext (fun i=>congrArg (fun x=>x.2.2) (arrays.lookup_eq i))
 let incidence := buildIncidences src dst (List.finRange (atomSubgraph D cert c).m)
 have hadj : incidence.val=(atomSubgraph D cert c).adj := by
   funext v
   rw [buildIncidences_val,hu,hv]
   simp only [atomSubgraph]
   apply List.filter_congr
   intro e he
   apply decide_eq_decide.mpr
   constructor
   · rintro (h|h)
     · exact Or.inl (congrArg Fin.val h)
     · exact Or.inr (congrArg Fin.val h)
   · rintro (h|h)
     · exact Or.inl (Fin.ext h)
     · exact Or.inr (Fin.ext h)
 let graph : Multigraph := {
   n := (atomSubgraph D cert c).n
   m := (atomSubgraph D cert c).m
   u := src
   v := dst
   w := weight
   w_nonneg := by rw [hw]; exact (atomSubgraph D cert c).w_nonneg
   adj := incidence.val
   adj_mem := by rw [hadj,hu,hv]; exact (atomSubgraph D cert c).adj_mem
   adj_nodup := by rw [hadj]; exact (atomSubgraph D cert c).adj_nodup
   adj_sum_len := by rw [hadj]; exact (atomSubgraph D cert c).adj_sum_len
 }
 have heq : graph=atomSubgraph D cert c := by
   dsimp only [graph]
   simp only [hu,hv,hw,hadj]
 exact {val := ⟨graph,heq⟩,trace := incidence.trace}

theorem buildGraph_cost :
 (arrays.buildGraph).cost ≤ (atomSubgraph D cert c).n+7*(atomSubgraph D cert c).m := by
 change (buildIncidences (fun i=>(arrays.lookup i).1) (fun i=>(arrays.lookup i).2.1)
   (List.finRange (atomSubgraph D cert c).m)).cost ≤ _
 have h := buildIncidences_cost (fun i=>(arrays.lookup i).1) (fun i=>(arrays.lookup i).2.1)
   (List.finRange (atomSubgraph D cert c).m)
 simpa only [List.length_finRange] using h

end AtomGraphArrays
variable (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (buckets : AtomEdgeBuckets C)

noncomputable def buildAtomGraphArrays (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) : Comp (AtomGraphArrays (D := D) (cert := cert) c) :=
 Comp.bind (Comp.emit .arrayRead
   (⟨buckets.edges c,buckets.exact c hc⟩ : {es : List (Fin (auxGraph D cert).m) // es=atomEdgeListOf D cert c})) fun input =>
 let es : List {e : Fin (auxGraph D cert).m // e∈atomEdgeListOf D cert c} :=
   input.val.attach.map (fun e=>⟨e.val,by exact (congrArg (fun vs : List (Fin (auxGraph D cert).m)=>e.val∈vs) input.property).mp e.property⟩)
 let run := materializeAtomEdges C packed c hc es #[]
 have he : es.map (canonicalAtomEdge c)=(atomEdgeListOf D cert c).attach.map (canonicalAtomEdge c) := by
   rcases input with ⟨vs,he⟩
   cases he
   simp only [es,List.map_map]
   rfl
 {val := ⟨run.val,by
   have h := materializeAtomEdges_val C packed c hc es #[]
   simp only [Array.toList_empty,List.nil_append] at h
   exact h.trans he⟩,
  trace := run.trace}

theorem buildAtomGraphArrays_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 (buildAtomGraphArrays C packed buckets c hc).cost = 1+8*(atomSubgraph D cert c).m := by
 let input : {es : List (Fin (auxGraph D cert).m) // es=atomEdgeListOf D cert c} :=
   ⟨buckets.edges c,buckets.exact c hc⟩
 let es : List {e : Fin (auxGraph D cert).m // e∈atomEdgeListOf D cert c} :=
   input.val.attach.map (fun e=>⟨e.val,
     (congrArg (fun vs : List (Fin (auxGraph D cert).m)=>e.val∈vs) input.property).mp e.property⟩)
 unfold buildAtomGraphArrays
 rw [Comp.bind_cost']
 change 1+(materializeAtomEdges C packed c hc es #[]).cost = _
 rw [materializeAtomEdges_cost]
 have hl : es.length=(atomEdgeListOf D cert c).length := by
   simp only [es,List.length_map,List.length_attach]
   exact congrArg List.length input.property
 rw [hl]
 rfl

noncomputable def buildActualAtomGraph (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) : Comp {graph : Multigraph // graph=atomSubgraph D cert c} :=
 Comp.bind (buildAtomGraphArrays C packed buckets c hc) fun arrays => arrays.buildGraph

theorem buildActualAtomGraph_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 (buildActualAtomGraph C packed buckets c hc).cost ≤
 (atomSubgraph D cert c).n+15*(atomSubgraph D cert c).m+1 := by
 have ha := buildAtomGraphArrays_cost C packed buckets c hc
 have hg := ((buildAtomGraphArrays C packed buckets c hc).val).buildGraph_cost
 simp only [buildActualAtomGraph,Comp.bind_cost']
 omega

noncomputable def buildActualAtomSpanningTree (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) : Comp (SpanningTree (atomSubgraph D cert c)) :=
 Comp.bind (buildActualAtomGraph C packed buckets c hc) fun graph =>
 let tree := buildMST graph.val (graph.property.symm ▸ atomSubgraph_connected D cert c)
   (graph.property.symm ▸ (by
     change 1 ≤ (atomVertList D cert c).length
     rw [atomVertList_length]
     exact Finset.card_pos.mpr (atomOf_nonempty D cert c)))
 {val := graph.property ▸ tree.val,trace := tree.trace}

theorem buildActualAtomSpanningTree_val (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 (buildActualAtomSpanningTree C packed buckets c hc).val=atomSpanningTree D cert c := by
 unfold buildActualAtomSpanningTree
 rw [Comp.bind_val']
 generalize (buildActualAtomGraph C packed buckets c hc).val=graph
 rcases graph with ⟨graph,hg⟩
 cases hg
 unfold atomSpanningTree buildAtomSpanningTree
 rfl

theorem buildActualAtomSpanningTree_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 ((buildActualAtomSpanningTree C packed buckets c hc).cost : ℝ) ≤
 2017 * (((atomSubgraph D cert c).m : ℝ) +
   (atomSubgraph D cert c).n*tau (atomSubgraph D cert c).n) := by
 have hg : ((buildActualAtomGraph C packed buckets c hc).cost : ℝ) ≤
   (atomSubgraph D cert c).n+15*(atomSubgraph D cert c).m+1 := by
   exact_mod_cast buildActualAtomGraph_cost C packed buckets c hc
 have ht := buildAtomSpanningTree_cost D cert c
 have hn : 1 ≤ (atomSubgraph D cert c).n := by
   change 1 ≤ (atomVertList D cert c).length
   rw [atomVertList_length]
   exact Finset.card_pos.mpr (atomOf_nonempty D cert c)
 have hnr : (1:ℝ) ≤ (atomSubgraph D cert c).n := by exact_mod_cast hn
 have hτ := tau_ge_two (atomSubgraph D cert c).n
 have hnt : (atomSubgraph D cert c).n ≤
   (atomSubgraph D cert c).n*tau (atomSubgraph D cert c).n := by nlinarith
 have he : (buildActualAtomSpanningTree C packed buckets c hc).cost =
   (buildActualAtomGraph C packed buckets c hc).cost+(buildAtomSpanningTree D cert c).cost := by
   unfold buildActualAtomSpanningTree
   rw [Comp.bind_cost']
   congr 1
   generalize (buildActualAtomGraph C packed buckets c hc).val=graph
   rcases graph with ⟨graph,hg⟩
   cases hg
   rfl
 rw [he,Nat.cast_add]
 have hm : (0:ℝ) ≤ (atomSubgraph D cert c).m := Nat.cast_nonneg _
 linarith

end SSSP.Auxiliary
