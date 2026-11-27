import SSSP.Auxiliary.TreePieceRootConstruction
import SSSP.Auxiliary.GraphPieceRuntime
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure TreePieceRuntime where
 edges : List (Fin (auxGraph D cert).m)
 nodup : edges.Nodup
 edges_spec : edges.toFinset=treePieceEdgeSet D cert
 components : GraphComponentData (auxGraph D cert).toMultigraph edges
 roots : TreePieceRootCache (D := D) (cert := cert)

noncomputable def buildTreePieceRuntime
 (graph : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v) :
 Comp (TreePieceRuntime (D := D) (cert := cert)) :=
 Comp.bind (buildTreePieceEdgeList D cert flags flags_spec graph.edges graph.edges_spec graph.edges_nodup) fun edges =>
 Comp.bind (buildGraphComponentData (auxGraph D cert).toMultigraph edges.val) fun components =>
 Comp.bind (buildTreePieceRootCache components edges.property.2 depth hdepth) fun roots =>
 Comp.pure ⟨edges.val,edges.property.1,edges.property.2,components,roots⟩

theorem buildTreePieceRuntime_cost
 (graph : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v) :
 ((buildTreePieceRuntime graph flags flags_spec depth hdepth).cost : ℝ) ≤
 135*(((auxGraph D cert).m : ℝ)+(auxGraph D cert).n*tau (auxGraph D cert).n) := by
 let edgeRun := buildTreePieceEdgeList D cert flags flags_spec graph.edges graph.edges_spec graph.edges_nodup
 let components := (buildGraphComponentData (auxGraph D cert).toMultigraph edgeRun.val.val).val
 have he : (edgeRun.cost : ℝ) ≤ 3*graph.edges.length := by
   exact_mod_cast buildTreePieceEdgeList_cost D cert flags flags_spec graph.edges graph.edges_spec graph.edges_nodup
 have hc := buildGraphComponentData_cost (auxGraph D cert).toMultigraph (auxGraph D cert).n_pos edgeRun.val.val
 have hr : ((buildTreePieceRootCache components edgeRun.val.property.2 depth hdepth).cost : ℝ) ≤
     12*(auxGraph D cert).n := by exact_mod_cast buildTreePieceRootCache_cost components edgeRun.val.property.2 depth hdepth
 have hgraph : graph.edges.length ≤ (auxGraph D cert).m := by
   simpa only [Fintype.card_fin] using graph.edges_nodup.length_le_card
 have htree : edgeRun.val.val.length ≤ (auxGraph D cert).m := by
   simpa only [Fintype.card_fin] using edgeRun.val.property.1.length_le_card
 have hgraphR : (graph.edges.length : ℝ) ≤ (auxGraph D cert).m := by exact_mod_cast hgraph
 have htreeR : (edgeRun.val.val.length : ℝ) ≤ (auxGraph D cert).m := by exact_mod_cast htree
 have hn : (0:ℝ) ≤ (auxGraph D cert).n := Nat.cast_nonneg _
 have hτ := tau_ge_two (auxGraph D cert).n
 have hnt : (auxGraph D cert).n ≤ (auxGraph D cert).n*tau (auxGraph D cert).n := by nlinarith
 unfold buildTreePieceRuntime
 simp only [Comp.bind_cost',Comp.pure_cost,Nat.cast_add,Nat.cast_zero]
 change (edgeRun.cost : ℝ)+(((buildGraphComponentData (auxGraph D cert).toMultigraph edgeRun.val.val).cost : ℝ)+
   (((buildTreePieceRootCache components edgeRun.val.property.2 depth hdepth).cost : ℝ)+0)) ≤ _
 have hm : (0:ℝ) ≤ (auxGraph D cert).m := Nat.cast_nonneg _
 linarith

end SSSP.Auxiliary
