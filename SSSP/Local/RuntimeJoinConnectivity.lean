import SSSP.Local.RuntimeMSTThresholdConnectivity
import SSSP.Local.LocalJoinSemantics

/-! Actual runtime MST choices preserve the local join graph's threshold SCCs. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  {n : ℕ} (index : StateVertex (localRadialParams G T D) ≃ Fin n)
  (partition : RuntimeBlockPartition (localRadialParams G T D) index)
  (arcs : List (RadialArcRecord (localRadialParams G T D)))
  (ha : ∀x y k,(x,y,k)∈arcs ↔ (localRadialParams G T D).HasArc x y k)
  (blocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialMacroFreeGraph (localRadialParams G T D) index arcs)
    (fun v=>partition.stateBlock v=B))

 def RuntimeJoinEdge (W : ℝ) : JoinVertex G T D → JoinVertex G T D → Prop
  | .inl x,.inl y => runtimeTreeThresholdStep (localRadialParams G T D) index partition arcs blocks W x y
  | a,b => JoinEdge G T D (fun w=>w≤W) a b

include ha in
 theorem runtimeJoinEdge_to_paper (W : ℝ) (a b : JoinVertex G T D)
    (h : RuntimeJoinEdge G T D index partition arcs blocks W a b) :
    Relation.ReflTransGen (JoinEdge G T D (fun w=>w≤W)) a b := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have hc := (runtimeTree_thresholdConnectivity (localRadialParams G T D) index partition arcs ha blocks W x y).mp
        (Relation.ReflTransGen.single h)
      exact Relation.ReflTransGen.lift Sum.inl (fun u v huv=>huv) x y hc
    | inr p => exact Relation.ReflTransGen.single h
  | inr p => cases b <;> exact Relation.ReflTransGen.single h

include ha in
 theorem paperJoinEdge_to_runtime (W : ℝ) (a b : JoinVertex G T D)
    (h : JoinEdge G T D (fun w=>w≤W) a b) :
    Relation.ReflTransGen (RuntimeJoinEdge G T D index partition arcs blocks W) a b := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have hc := (runtimeTree_thresholdConnectivity (localRadialParams G T D) index partition arcs ha blocks W x y).mpr
        (Relation.ReflTransGen.single h)
      exact Relation.ReflTransGen.lift Sum.inl (fun u v huv=>huv) x y hc
    | inr p => exact Relation.ReflTransGen.single h
  | inr p => cases b <;> exact Relation.ReflTransGen.single h

include ha in
 theorem runtimeJoinConnectivity (W : ℝ) (a b : JoinVertex G T D) :
    Relation.ReflTransGen (RuntimeJoinEdge G T D index partition arcs blocks W) a b ↔
      Relation.ReflTransGen (JoinEdge G T D (fun w=>w≤W)) a b := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift' id (runtimeJoinEdge_to_paper G T D index partition arcs ha blocks W) a b h
  · intro h
    exact Relation.ReflTransGen.lift' id (paperJoinEdge_to_runtime G T D index partition arcs ha blocks W) a b h

include ha in
 theorem runtimeJoin_scc (hmst : T.IsMST) (W : ℝ) (hW : 0≤W)
    (x y : StateVertex (localRadialParams G T D)) :
    Relation.ReflTransGen (RuntimeJoinEdge G T D index partition arcs blocks W) (.inl x) (.inl y) ↔
      DirThresholdSCC G T D (fun w=>w≤W) x y := by
  rw [runtimeJoinConnectivity G T D index partition arcs ha blocks W]
  exact threshold_join_iff_scc G T hmst D hW (fun hle hbound=>hle.trans hbound) x y

end SSSP.Local
