import SSSP.Auxiliary.OwnerMarkerPreparation
import SSSP.Auxiliary.OwnerCoordinatesRuntime
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

/-- Construct the complete index and certified activation array from retained
physical preprocessing and a retained tree-query index. Numerical edge input
arrays are explicit static inputs; no distance solution or trace budget is an
input. Every component computation contributes its own actual trace. -/
noncomputable def prepareOwnerRuntime
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert)) :
    Comp (CertifiedOwnerSchedulerInput D cert hmst) :=
  Comp.bind (buildOwnerIndexTables data hmst source target weight hsource htarget hweight treeIndex) fun tables=>
  Comp.bind (prepareOwnerMarkers data hmst) fun markers=>
    prepareOwnerSchedulerFromTables data hmst tables markers.markers markers.rows

/-- Actual request join and activation work is linear in the original graph;
shared row storage prevents a per-family calendar duplication factor. -/
theorem prepareOwnerSchedulerFromTables_cost_global
    (tables : OwnerIndexTables data hmst)
    (markers : OwnerMarkerPreparation (D := D) (cert := cert)) :
    (prepareOwnerSchedulerFromTables data hmst tables markers.markers markers.rows).cost≤46000*(G.n+1) := by
  have hc:=prepareOwnerSchedulerFromTables_cost data hmst tables markers.markers markers.rows
  have hf : tables.families.topology.groups.size≤(auxGraph D cert).n := by
    have h:=(ownerFamilyGroups_count_le_members data hmst).trans (ownerFamilyGroups_member_total data hmst)
    simpa only [←tables.families.topology.groups_eq,Array.length_toList] using h
  have hn : (auxGraph D cert).n≤G.n:=auxN_le_n D
  have hlog : Nat.clog 2 (21*(auxGraph D cert).n+1)≤21*(auxGraph D cert).n+1 := by
    apply Nat.clog_le_of_le_pow
    exact Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have hr:=markers.rows_size_le
  omega

theorem prepareOwnerRuntime_cost
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert)) :
    (prepareOwnerRuntime data hmst source target weight hsource htarget hweight treeIndex).cost≤
      (buildStoredLocalBundleTable data.atoms.components data.vertices data.edgeBuckets
        source target weight hsource htarget hweight hmst (fun v=>data.atoms.values.lookup v)).cost+
      (20*treeQueryOverhead+349)*((auxGraph D cert).n+1)+
      (prepareOwnerMarkers data hmst).cost+46000*(G.n+1) := by
  have ht:=buildOwnerIndexTables_cost data hmst source target weight hsource htarget hweight treeIndex
  have ha:=prepareOwnerSchedulerFromTables_cost_global data hmst
    (buildOwnerIndexTables data hmst source target weight hsource htarget hweight treeIndex).val
    (prepareOwnerMarkers data hmst).val
  simp only [prepareOwnerRuntime,Comp.bind_cost']
  omega

/-- Execute the full prepared owner scheduler, then expose its returned
original-vertex coordinate array with exact equality to the paper's J. -/
noncomputable def computeOwnerCoordinatesFromRuntime
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀v,projection v=auxProj D v) :
    Comp {coordinate : Fin G.n → ℝ // ∀v,coordinate v=J D cert v} :=
  computeOwnerCoordinatesRuntime D cert hmst
    (prepareOwnerRuntime data hmst source target weight hsource htarget hweight treeIndex)
    projection projection_eq
theorem computeOwnerCoordinatesFromRuntime_cost
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀v,projection v=auxProj D v) :
    ((computeOwnerCoordinatesFromRuntime data hmst source target weight hsource htarget hweight
      treeIndex projection projection_eq).cost : ℝ)≤
      ((prepareOwnerRuntime data hmst source target weight hsource htarget hweight treeIndex).cost : ℝ)+
      1600000000*(treeQueryOverhead : ℝ)*((G.m : ℝ)+(G.n : ℝ)*tau G.n)+5*(G.n : ℝ)+1 :=
  computeOwnerCoordinatesRuntime_cost D cert hmst
    (prepareOwnerRuntime data hmst source target weight hsource htarget hweight treeIndex)
    projection projection_eq
end SSSP.Auxiliary
