import SSSP.Auxiliary.PreparedAtom
import SSSP.Auxiliary.StoredAtomGraphConstruction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] SSSP.Primitives.growthPass SSSP.Primitives.buildMST SSSP.Primitives.buildMSTSelection
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (buckets : AtomEdgeBuckets C)
 (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
 (weight : Fin (auxGraph D cert).m → ℝ)
 (source_eq : ∀e,source e=(auxGraph D cert).u e)
 (target_eq : ∀e,target e=(auxGraph D cert).v e)
 (weight_eq : ∀e,weight e=(auxGraph D cert).w e)
private theorem selectionCost_congr (left right : PosGraph) (equal : left=right) :
 (buildMSTSelection left.toMultigraph left.connected left.n_pos).cost=
   (buildMSTSelection right.toMultigraph right.connected right.n_pos).cost := by
 cases equal
 rfl

private theorem promotedSelection_cost (c : Fin (auxGraph D cert).n)
 (graph : {graph : Multigraph //graph=atomSubgraph D cert c}) :
 (buildMSTSelection (promoteAtomGraph c graph).val.toMultigraph
   (promoteAtomGraph c graph).val.connected (promoteAtomGraph c graph).val.n_pos).cost=
 (buildMSTSelection (atomSubgraph D cert c) (atomSubgraph_connected D cert c)
   (atomPosGraph D cert c).n_pos).cost :=
 selectionCost_congr _ _ (promoteAtomGraph c graph).property

set_option cleanup.letToHave false in
noncomputable def buildStoredPreparedAtom (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c) :
 Comp (PreparedAtom (D := D) (cert := cert) c) :=
 Comp.bind (buildStoredActualAtomGraph C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs) fun graph =>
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
theorem buildStoredPreparedAtom_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c) :
 ((buildStoredPreparedAtom C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs).cost : ℝ) ≤
 2030 * (((atomSubgraph D cert c).m : ℝ) +
   (atomSubgraph D cert c).n*tau (atomSubgraph D cert c).n) := by
 have he : (buildStoredPreparedAtom C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs).cost =
   (buildStoredActualAtomGraph C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs).cost+
     (buildMSTSelection (atomSubgraph D cert c) (atomSubgraph_connected D cert c)
       (atomPosGraph D cert c).n_pos).cost := by
   unfold buildStoredPreparedAtom
   rw [Comp.bind_cost']
   exact congrArg (fun cost =>
     (buildStoredActualAtomGraph C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs).cost+cost)
     (promotedSelection_cost c
       (buildStoredActualAtomGraph C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs).val)

 have hg : ((buildStoredActualAtomGraph C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs).cost : ℝ)≤
   (atomSubgraph D cert c).n+15*(atomSubgraph D cert c).m+1 := by
   exact_mod_cast buildStoredActualAtomGraph_cost C packed buckets source target weight source_eq target_eq weight_eq c hc inverse hs
 have hmst := buildMSTSelection_cost (atomSubgraph D cert c) (atomSubgraph_connected D cert c)
   (atomPosGraph D cert c).n_pos
 have hn : (1:ℝ)≤(atomSubgraph D cert c).n := by exact_mod_cast (atomPosGraph D cert c).n_pos
 have hτ := tau_ge_two (atomSubgraph D cert c).n
 have hnt : (atomSubgraph D cert c).n≤(atomSubgraph D cert c).n*tau (atomSubgraph D cert c).n := by nlinarith
 have hM : (0:ℝ)≤(atomSubgraph D cert c).m := Nat.cast_nonneg _
 rw [he,Nat.cast_add]
 linarith

end SSSP.Auxiliary
