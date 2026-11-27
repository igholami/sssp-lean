import SSSP.Auxiliary.OwnerRuntimePreparation
import SSSP.Auxiliary.OwnerMarkerPreparationCost
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

/-- The only unclosed preprocessing complexity term is the actual stored
local-bundle constructor. All other index, marker, endpoint and activation
work has a concrete linear bound (with the retained tree-query overhead). -/
theorem prepareOwnerRuntime_cost_local_term
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert)) :
    (prepareOwnerRuntime data hmst source target weight hsource htarget hweight treeIndex).cost≤
      (buildStoredLocalBundleTable data.atoms.components data.vertices data.edgeBuckets
        source target weight hsource htarget hweight hmst (fun v=>data.atoms.values.lookup v)).cost+
      (20*treeQueryOverhead+220349)*(G.n+1)+56*(auxGraph D cert).m := by
  have hp:=prepareOwnerRuntime_cost data hmst source target weight hsource htarget hweight treeIndex
  have hm:=prepareOwnerMarkers_cost data hmst
  have hn : (auxGraph D cert).n≤G.n:=auxN_le_n D
  have hq:=Nat.mul_le_mul_left (20*treeQueryOverhead+349) (Nat.add_le_add_right hn 1)
  nlinarith
end SSSP.Auxiliary
