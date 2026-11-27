import SSSP.Auxiliary.ActualReplaceable
import SSSP.Primitives.MSTSelection
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] SSSP.Primitives.growthPass SSSP.Primitives.buildMST SSSP.Primitives.buildMSTSelection
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def promoteAtomGraph (c : Fin (auxGraph D cert).n)
 (graph : {graph : Multigraph // graph=atomSubgraph D cert c}) :
 {actual : PosGraph // actual=atomPosGraph D cert c} := by
 let pos : PosGraph := {
   toMultigraph := graph.val
   n_pos := graph.property.symm ▸ (atomPosGraph D cert c).n_pos
   w_pos := graph.property.symm ▸ (atomPosGraph D cert c).w_pos
   connected := graph.property.symm ▸ (atomPosGraph D cert c).connected
 }
 have he : pos=atomPosGraph D cert c := by
   rcases graph with ⟨graph,hg⟩
   cases hg
   rfl
 exact ⟨pos,he⟩

noncomputable def atomInverseLookup (c : Fin (auxGraph D cert).n)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c)
 (i : Fin (atomPosGraph D cert c).n) : Fin (auxGraph D cert).n :=
 inverse[i.val]'(by
  have h := congrArg List.length hs
  simp only [Array.length_toList] at h
  rw [h]
  exact i.isLt)

theorem atomInverseLookup_eq (c : Fin (auxGraph D cert).n)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c)
 (i : Fin (atomPosGraph D cert c).n) :
 atomInverseLookup c inverse hs i=atomVertProj D cert c i := by
 have h := congrArg (fun xs : List (Fin (auxGraph D cert).n)=>xs[i.val]?) hs
 have hi : i.val < inverse.size := by
   have hl := congrArg List.length hs
   simp only [Array.length_toList] at hl
   rw [hl]; exact i.isLt
 rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt] at h
 exact Option.some.inj h

structure PreparedAtom (c : Fin (auxGraph D cert).n) where
 graph : PosGraph
 graph_eq : graph=atomPosGraph D cert c
 projection : Fin graph.n → Fin (auxGraph D cert).n
 projection_eq : ∀v,projection v=atomVertProj D cert c (graph_eq ▸ v)
 tree : SpanningTree graph.toMultigraph
 tree_eq : ((congrArg PosGraph.toMultigraph graph_eq) ▸ tree : SpanningTree (atomPosGraph D cert c).toMultigraph)=atomSpanningTree D cert c
 selected : List (Fin graph.m)
 selected_nodup : selected.Nodup
 selected_spec : selected.toFinset=tree.edges
 flags : Fin graph.m → Bool
 flags_spec : ∀e,flags e=true ↔ e∈tree.edges

private theorem selectionCost_congr (left right : PosGraph) (equal : left=right) :
 (buildMSTSelection left.toMultigraph left.connected left.n_pos).cost=
   (buildMSTSelection right.toMultigraph right.connected right.n_pos).cost := by
 cases equal
 rfl

private theorem promotedAtomSelection_cost (c : Fin (auxGraph D cert).n)
 (graph : {graph : Multigraph // graph=atomSubgraph D cert c}) :
 (buildMSTSelection (promoteAtomGraph c graph).val.toMultigraph
   (promoteAtomGraph c graph).val.connected (promoteAtomGraph c graph).val.n_pos).cost=
 (buildMSTSelection (atomSubgraph D cert c) (atomSubgraph_connected D cert c)
   (atomPosGraph D cert c).n_pos).cost :=
 selectionCost_congr _ _ (promoteAtomGraph c graph).property

variable (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (buckets : AtomEdgeBuckets C)

set_option cleanup.letToHave false in
noncomputable def buildPreparedAtom (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c) :
 Comp (PreparedAtom (D := D) (cert := cert) c) :=
 Comp.bind (buildActualAtomGraph C packed buckets c hc) fun graph =>
 let pos := promoteAtomGraph c graph
 let run := buildMSTSelection pos.val.toMultigraph pos.val.connected pos.val.n_pos
 have ht : ((congrArg PosGraph.toMultigraph pos.property) ▸ run.val.tree : SpanningTree (atomPosGraph D cert c).toMultigraph)=atomSpanningTree D cert c := by
   dsimp only [run]
   generalize pos=actual
   rcases actual with ⟨actual,he⟩
   cases he
   rw [(buildMSTSelection (atomPosGraph D cert c).toMultigraph (atomPosGraph D cert c).connected (atomPosGraph D cert c).n_pos).val.tree_eq]
   unfold atomSpanningTree buildAtomSpanningTree
   rfl
 {val := {
   graph := pos.val
   graph_eq := pos.property
   projection := fun v=>atomInverseLookup c inverse hs (pos.property ▸ v)
   projection_eq := fun v=>atomInverseLookup_eq c inverse hs (pos.property ▸ v)
   tree := run.val.tree
   tree_eq := ht
   selected := run.val.selected
   selected_nodup := run.val.selected_nodup
   selected_spec := run.val.selected_spec
   flags := run.val.flags
   flags_spec := run.val.flags_spec
 },trace := run.trace}

set_option maxHeartbeats 1600000 in
theorem buildPreparedAtom_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c) :
 ((buildPreparedAtom C packed buckets c hc inverse hs).cost : ℝ) ≤
 2030 * (((atomSubgraph D cert c).m : ℝ) +
   (atomSubgraph D cert c).n*tau (atomSubgraph D cert c).n) := by
 have he : (buildPreparedAtom C packed buckets c hc inverse hs).cost =
   (buildActualAtomGraph C packed buckets c hc).cost+
     (buildMSTSelection (atomSubgraph D cert c) (atomSubgraph_connected D cert c)
       (atomPosGraph D cert c).n_pos).cost := by
   unfold buildPreparedAtom
   rw [Comp.bind_cost']
   exact congrArg (fun cost =>(buildActualAtomGraph C packed buckets c hc).cost+cost)
     (promotedAtomSelection_cost c (buildActualAtomGraph C packed buckets c hc).val)

 have hg : ((buildActualAtomGraph C packed buckets c hc).cost : ℝ)≤
   (atomSubgraph D cert c).n+15*(atomSubgraph D cert c).m+1 := by
   exact_mod_cast buildActualAtomGraph_cost C packed buckets c hc
 have hmst := buildMSTSelection_cost (atomSubgraph D cert c) (atomSubgraph_connected D cert c)
   (atomPosGraph D cert c).n_pos
 have hn : (1:ℝ)≤(atomSubgraph D cert c).n := by exact_mod_cast (atomPosGraph D cert c).n_pos
 have hτ := tau_ge_two (atomSubgraph D cert c).n
 have hnt : (atomSubgraph D cert c).n≤(atomSubgraph D cert c).n*tau (atomSubgraph D cert c).n := by nlinarith
 have hM : (0:ℝ)≤(atomSubgraph D cert c).m := Nat.cast_nonneg _
 rw [he,Nat.cast_add]
 linarith

noncomputable def PreparedAtom.replaceable (c : Fin (auxGraph D cert).n)
 (prepared : PreparedAtom (D := D) (cert := cert) c) (hmst : T.IsMST)
 (hr : c≠auxRoot D cert) :
 {atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert c) //
   atom=atomReplaceable D cert hmst c hr} :=
 replaceableUsingData (atomReplaceable D cert hmst c hr) prepared.graph prepared.graph_eq
   prepared.projection prepared.projection_eq prepared.tree (by
     rcases prepared with ⟨graph,hg,proj,hp,tree,ht,selected,hnd,hs,flags,hflags⟩
     cases hg
     change tree=atomSpanningTree D cert c at ht
     change tree=atomSpanningTree D cert c
     exact ht)

noncomputable def PreparedAtom.replaceableAtWidth (c : Fin (auxGraph D cert).n)
 (prepared : PreparedAtom (D := D) (cert := cert) c) (hmst : T.IsMST)
 (hr : c≠auxRoot D cert) (width : ℝ) (hwidth : width=qVal D cert c) :
 {atom : ReplaceableAtom (auxGraph D cert).toMultigraph width //
   (hwidth ▸ atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert c))=
     atomReplaceable D cert hmst c hr} :=
 let reference := prepared.replaceable c hmst hr
 let atom : ReplaceableAtom (auxGraph D cert).toMultigraph width := hwidth.symm ▸ reference.val
 ⟨atom,by cases hwidth; exact reference.property⟩

end SSSP.Auxiliary
