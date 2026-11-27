import SSSP.Local.RuntimeRoundedForest
import SSSP.Local.StoredRadialTableConstruction

/-! Full actual radial preparation and rounded local-forest construction from
retained coordinate/macro input arrays. The input computation is sequenced once. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  (pivots : List (Fin G.n)) (hn : pivots.Nodup) (hp : ∀v,v∈pivots ↔ v∈D.A)

noncomputable def computeRuntimeRadialForest (hmst : T.IsMST)
    (input : Comp (StoredRadialCoordinateInput (localRadialParams G T D)))
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    Comp (RuntimeRoundedForest G T D pivots hn hp) :=
  Comp.bind input fun arrays=>
  Comp.bind (buildStoredRadialTables (localRadialParams G T D) arrays) fun tables=>
    buildRuntimeRoundedForest G T D pivots hn hp hmst tables cuts hc

 theorem computeRuntimeRadialForest_cost (hmst : T.IsMST)
    (input : Comp (StoredRadialCoordinateInput (localRadialParams G T D)))
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    (computeRuntimeRadialForest G T D pivots hn hp hmst input cuts hc).cost=
      input.cost+(buildStoredRadialTables (localRadialParams G T D) input.val).cost+
        (buildRuntimeRoundedForest G T D pivots hn hp hmst
          (buildStoredRadialTables (localRadialParams G T D) input.val).val cuts hc).cost := by
  simp only [computeRuntimeRadialForest,Comp.bind_cost',Nat.add_assoc]

end SSSP.Local
