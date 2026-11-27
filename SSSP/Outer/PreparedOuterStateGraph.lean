import SSSP.Outer.OuterStateConstruction

/-! Retain the actual numeric state graph, native entries and its size proof
from the executed outer preparation. No canonical finite-type numbering or
existential arc list is used by this graph projection. Star propagation is a
separate stage and still requires its numeric backend wiring. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}

structure PreparedOuterStateGraph where
  values : OuterStateData D cert hmst tables
  arcs_le : values.preparation.radial.state.graph.M ≤ 8*G.m+9*G.n

namespace PreparedOuterStateGraph
variable (output : PreparedOuterStateGraph (D := D) (cert := cert) (hmst := hmst) (tables := tables))

abbrev graph : StateGraph G.toMultigraph := output.values.preparation.radial.state.graph
abbrev index : AugState D cert hmst ≃ Fin output.graph.N := output.values.preparation.special.index
abbrev nativeEntry : Fin G.n → Fin output.graph.N := output.values.preparation.radial.nativeEntry

 theorem states_le : output.graph.N ≤ 6*G.n := output.values.preparation.special.size_le
 theorem native_projection (v : Fin G.n) : output.graph.proj (output.nativeEntry v)=v :=
  output.values.preparation.radial.native_projection v

 theorem geodesic_realized (s t : Fin G.n) (p : G.toMultigraph.Walk s t)
    (hgeo : ∀q : G.toMultigraph.Walk s t,p.len≤q.len) :
    ∃y : Fin output.graph.N,output.graph.proj y=t ∧
      ∃q : output.graph.Walk (output.nativeEntry s) y,q.len=p.len :=
  output.values.preparation.radial.geodesic_realized s t p hgeo

 theorem threshold_scc_iff (predicate : ℝ → Prop) (h0 : predicate 0)
    (down : ∀{a b : ℝ},a≤b→predicate b→predicate a) (x y : AugState D cert hmst) :
    StateDirSCC output.graph (fun e => predicate (output.graph.len e)) (output.index x) (output.index y) ↔
      OuterDirThresholdSCC D cert hmst predicate x y :=
  output.values.preparation.radial.state.threshold_scc_iff predicate h0 down x y

end PreparedOuterStateGraph

noncomputable def buildPreparedOuterStateGraph
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v=J D cert v) :
    Comp (PreparedOuterStateGraph (D := D) (cert := cert) (hmst := hmst) (tables := tables)) :=
  (buildOuterStateGraphAndThreshold D cert hmst tables tree coordinate hc).bindWith fun values hvalues =>
    Comp.pure ⟨values,by
      rw [hvalues]
      change (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val.radial.state.network.arcs.size ≤ _
      exact buildStoredOuterGraphPreparation_network_size (hmst := hmst) (tables := tables) tree coordinate hc⟩

 theorem buildPreparedOuterStateGraph_cost
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v=J D cert v) :
    (buildPreparedOuterStateGraph (hmst := hmst) (tables := tables) tree coordinate hc).cost =
      (buildOuterStateGraphAndThreshold D cert hmst tables tree coordinate hc).cost := by
  rw [buildPreparedOuterStateGraph,Comp.bindWith_cost,Comp.pure_cost,Nat.add_zero]

end SSSP.Outer
