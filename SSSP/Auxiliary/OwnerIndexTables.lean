import SSSP.Auxiliary.OwnerSchedulerAssembly
import SSSP.Auxiliary.OwnerFamilyPreparation
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

structure OwnerIndexTables where
  locals : StoredLocalBundleTable data.atoms.components hmst
  natives : OwnerNativeCache data.atoms.components data.vertices data.catalog hmst locals
  families : OwnerFamilyPreparation data hmst

/-- Execute the local-bundle table, native-position cache, and complete family
metadata construction. Marker arrays are built separately from shared piece
plans; no semantic distance solution is part of this input or output. -/
noncomputable def buildOwnerIndexTables
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert)) :
    Comp (OwnerIndexTables data hmst) :=
  Comp.bind (buildStoredLocalBundleTable data.atoms.components data.vertices data.edgeBuckets
    source target weight hsource htarget hweight hmst (fun v=>data.atoms.values.lookup v)) fun locals=>
  Comp.bind (buildOwnerNativeCache data.atoms.components data.vertices data.catalog hmst locals) fun natives=>
  Comp.bind (prepareOwnerFamilies data hmst
    (fun a=>(ownerPreparedBundle data hmst locals a).diameter)
    (fun a=>(ownerPreparedBundle data hmst locals a).diameter_eq)
    treeIndex data.atoms.radii.upper data.atoms.radii.upper_spec) fun families=>
      Comp.pure ⟨locals,natives,families⟩

/-- Aggregate table cost, exposing the local-bundle construction cost rather
than assuming the missing local preprocessing complexity theorem. -/
theorem buildOwnerIndexTables_cost
    (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
    (weight : Fin (auxGraph D cert).m → ℝ)
    (hsource : ∀e,source e=(auxGraph D cert).u e)
    (htarget : ∀e,target e=(auxGraph D cert).v e)
    (hweight : ∀e,weight e=(auxGraph D cert).w e)
    (treeIndex : TreeQueryIndex (auxRootedForest D cert)) :
    (buildOwnerIndexTables data hmst source target weight hsource htarget hweight treeIndex).cost≤
      (buildStoredLocalBundleTable data.atoms.components data.vertices data.edgeBuckets
        source target weight hsource htarget hweight hmst (fun v=>data.atoms.values.lookup v)).cost+
        (20*treeQueryOverhead+349)*((auxGraph D cert).n+1) := by
  let locals:=(buildStoredLocalBundleTable data.atoms.components data.vertices data.edgeBuckets
    source target weight hsource htarget hweight hmst (fun v=>data.atoms.values.lookup v)).val
  have hn:=buildOwnerNativeCache_cost data.atoms.components data.vertices data.catalog hmst locals
  have hf:=prepareOwnerFamilies_cost data hmst
    (fun a=>(ownerPreparedBundle data hmst locals a).diameter)
    (fun a=>(ownerPreparedBundle data hmst locals a).diameter_eq)
    treeIndex data.atoms.radii.upper data.atoms.radii.upper_spec
  simp only [buildOwnerIndexTables,Comp.bind_cost',Comp.pure_cost]
  change _+((buildOwnerNativeCache data.atoms.components data.vertices data.catalog hmst locals).cost+
    ((prepareOwnerFamilies data hmst
      (fun a=>(ownerPreparedBundle data hmst locals a).diameter)
      (fun a=>(ownerPreparedBundle data hmst locals a).diameter_eq)
      treeIndex data.atoms.radii.upper data.atoms.radii.upper_spec).cost+0))≤_
  nlinarith

noncomputable def OwnerIndexTables.index
    (tables : OwnerIndexTables data hmst)
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert)) :
    OwnerSchedulerIndex D cert hmst :=
  assembleOwnerSchedulerIndex data hmst tables.locals tables.natives tables.families.topology
    tables.families.headers (tables.families.gaps.get data tables.families.topology) markers
end SSSP.Auxiliary
