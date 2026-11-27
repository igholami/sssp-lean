import SSSP.Outer.StoredOuterGraphPreparation
import SSSP.Local.RuntimeRadialPreparationCost
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

 theorem prepareStoredOuterOrdinaryGraph_cost_le {tables : AuxEdgeTables D cert}
    (data : StoredPrunedIncidences D cert tables) (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v) :
    ((prepareStoredOuterOrdinaryGraph (hmst:=hmst) data coordinate hc).cost : ℝ)≤
      11684*(G.m : ℝ)+799*(G.n : ℝ)+560*(G.n : ℝ)*tau (4*G.n)+10 := by
  let P:=storedOuterRadialParams (hmst:=hmst) data coordinate hc
  let initial : StoredRadialCoordinateInput P := {
    coordinate:=coordinate
    coordinate_eq:=fun _=>rfl
    macroFlag:=P.isMacro
    macro_eq:=fun _=>rfl }
  let scalar:=buildStoredRadialTables P initial
  let prepared:=prepareRuntimeRadialGraph P scalar.val
  have hs:=buildStoredRadialTables_cost P initial
  change (scalar.cost : ℝ)≤(40*(4:ℝ)+200)*(G.n : ℝ)+200*(data.records.size : ℝ)+120*(G.n : ℝ)*tau G.n+10 at hs
  norm_num at hs
  have hp:=prepareRuntimeRadialGraph_cost P scalar.val
  change (prepared.cost : ℝ)≤11484*(data.records.size : ℝ)+439*(G.n : ℝ)+440*(G.n : ℝ)*tau (4*G.n) at hp
  have hm : (data.records.size : ℝ)≤G.m:=by exact_mod_cast data.size_le
  have ht : (G.n : ℝ)*tau G.n≤(G.n : ℝ)*tau (4*G.n):=
    mul_le_mul_of_nonneg_left (tau_mono (by omega)) (Nat.cast_nonneg G.n)
  have he : (prepareStoredOuterOrdinaryGraph (hmst:=hmst) data coordinate hc).cost=scalar.cost+prepared.cost:=
    prepareStoredOuterOrdinaryGraph_cost data coordinate hc
  rw [he,Nat.cast_add]
  nlinarith

 theorem buildStoredOuterGraphPreparation_cost_le (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v) :
    ((buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).cost : ℝ)≤
      11973*(G.m : ℝ)+1143*(G.n : ℝ)+560*(G.n : ℝ)*tau (4*G.n)+(cert.dict.length : ℝ)+10 := by
  let retained:=buildStoredOuterPrunedEdges D cert tables coordinate hc
  let edges:=buildStoredOuterEdgeTables D cert hmst tables retained
  let ordinary:=prepareStoredOuterOrdinaryGraph (hmst:=hmst) edges.val.incidences coordinate hc
  have hm:=buildStoredOuterGraphPreparation_cost D cert hmst tables tree coordinate hc
  change (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).cost≤
    ordinary.cost+cert.dict.length+289*G.m+344*G.n at hm
  have hmR : ((buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).cost : ℝ)≤
      (ordinary.cost : ℝ)+(cert.dict.length : ℝ)+289*(G.m : ℝ)+344*(G.n : ℝ):=by exact_mod_cast hm
  have ho:=prepareStoredOuterOrdinaryGraph_cost_le (hmst:=hmst) edges.val.incidences coordinate hc
  change (ordinary.cost : ℝ)≤_ at ho
  nlinarith

 theorem computeStoredOuterGraphPreparation_cost_le (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D)
    (coordinates : Comp {coordinate : Fin G.n→ℝ //∀v,coordinate v=J D cert v}) :
    ((computeStoredOuterGraphPreparation D cert hmst tables tree coordinates).cost : ℝ)≤
      (coordinates.cost : ℝ)+11973*(G.m : ℝ)+1143*(G.n : ℝ)+560*(G.n : ℝ)*tau (4*G.n)+(cert.dict.length : ℝ)+10 := by
  rw [computeStoredOuterGraphPreparation_cost,Nat.cast_add]
  have h:=buildStoredOuterGraphPreparation_cost_le (hmst:=hmst) tables tree coordinates.val.val coordinates.val.property
  linarith
end SSSP.Outer
