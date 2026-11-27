import SSSP.Auxiliary.OwnerNativeConstruction
import SSSP.Auxiliary.OwnerFamilyNumerical
import SSSP.Auxiliary.OwnerFamilySignedGaps
import SSSP.Auxiliary.OwnerMarkerNetwork
import SSSP.Auxiliary.OwnerSchedulerCore

/-! Assembly of the scheduler's static views from retained preprocessing arrays.
This module does not assert that constructing the inputs costs zero: each input
is the output of its corresponding traced builder. Scalar gap values below are
proof-level denotations of retained signed companion registers. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)
  (locals : StoredLocalBundleTable data.atoms.components hmst)
  (natives : OwnerNativeCache data.atoms.components data.vertices data.catalog hmst locals)
  (families : OwnerFamilyTopology data hmst)
  (headers : OwnerFamilyHeaderTable data families)
  (gaps : ∀f,OwnerFamilyGapArray data families f)

/-- Actual marker labels and topological order, with a proof-only markerEquiv to
paper vertices. The markerEquiv never supplies a numerical runtime address. -/
structure OwnerSchedulerMarkerData where
  arrays : OwnerMarkerArrays (D := D) (cert := cert)
  network : OwnerMarkerNetwork arrays.size
  markerEquiv : Fin arrays.size ≃ Fin (markerDAG D cert).k
  labels_eq : ∀ i, paperOwnerMarkerLabel (D := D) (cert := cert) (markerEquiv i) = arrays.labels i
  adjacency_eq : ∀ i j, j∈network.adjacency i ↔
    markerEquiv j∈(markerDAG D cert).adj (markerEquiv i)

noncomputable def ownerPreparedBundle (a : Fin data.catalog.packed.inverse.size) :=
  catalogLocalBundle data.atoms.components data.catalog hmst locals a

theorem ownerCatalog_rep_canonical (a : Fin data.catalog.packed.inverse.size) :
    atomRep D cert (data.catalog.rep a)=data.catalog.rep a := by
  have h := catalog_rep_fixed data.atoms.components data.catalog a
  rw [data.atoms.components.representative_spec] at h
  exact h

theorem ownerCatalog_rep_atom (a : Fin data.catalog.packed.inverse.size) :
    data.catalog.atomOfVertex data.atoms.components (data.catalog.rep a)
      (atomRep_ne_root D cert hmst (data.catalog.rep_mem a)) = a := by
  apply data.catalog.rep_injective
  rw [data.catalog.rep_atomOfVertex,ownerCatalog_rep_canonical data a]

theorem ownerHeader_width (f : Fin families.groups.size) :
    (headers.get data families f).width = familyQ D cert (families.familyID f).1 (families.familyID f).2 := by
  rw [(headers.get data families f).width_eq,(headers.get data families f).id_eq]

theorem ownerFamily_atom_member (a : Fin data.catalog.packed.inverse.size) :
    data.catalog.rep a∈familyAtoms D cert (families.familyID (families.familyOf a)).1
      (families.familyID (families.familyOf a)).2 := by
  apply (mem_familyOrderedAtoms_iff D cert _ _ _).mp
  rw [←families.familyOrder_reps]
  exact List.mem_map.mpr ⟨families.familyPosition a,List.mem_finRange _,
    congrArg data.catalog.rep (families.familyPosition_spec a)⟩

/-- A view of the computed local tables, family arrays, companion gap registers,
exit arrays, and marker order. Activation arrays start empty and are replaced
by the actual horizon-scan result before executing the owner scheduler. -/
noncomputable def assembleOwnerSchedulerIndex (markers : OwnerSchedulerMarkerData (D := D) (cert := cert)) :
    OwnerSchedulerIndex D cert hmst := {
  A := data.catalog.packed.inverse.size
  F := families.groups.size
  M := markers.arrays.size
  rep := data.catalog.rep
  rep_nonroot := fun a=>atomRep_ne_root D cert hmst (data.catalog.rep_mem a)
  rep_canonical := ownerCatalog_rep_canonical data
  bundle := fun a=>(ownerPreparedBundle data hmst locals a).bundle
  localN_pos := fun a=>(ownerPreparedBundle data hmst locals a).localN_pos
  evalAux := fun a=>(ownerPreparedBundle data hmst locals a).aux
  localRoot := fun a=>(ownerPreparedBundle data hmst locals a).root
  localRoot_mem := fun a=>(ownerPreparedBundle data hmst locals a).root_mem
  localRoot_all := fun a=>(ownerPreparedBundle data hmst locals a).root_all
  atomOfVertex := data.catalog.atomOfVertex data.atoms.components
  rep_atom := ownerCatalog_rep_atom data hmst
  atomOfVertex_spec := data.catalog.rep_atomOfVertex data.atoms.components
  native := fun v hv=>natives.native data.atoms.components data.vertices data.catalog hmst locals ⟨v,hv⟩
  native_eq := fun v hv=>natives.native_eq data.atoms.components data.vertices data.catalog hmst locals ⟨v,hv⟩
  native_proj := fun v hv=>by
    erw [natives.native_eq]
    erw [(ownerPreparedBundle data hmst locals (data.catalog.atomOfVertex data.atoms.components v hv)).bundle.cap.proj_eq,
      (ownerPreparedBundle data hmst locals (data.catalog.atomOfVertex data.atoms.components v hv)).bundle.cap.nativeEntry_localProj]
    exact atomVertProj_atomVertIdx D cert _ v _
  familyID := families.familyID
  familyID_mem := families.familyID_mem
  familyID_inj := families.familyID_inj
  familyOf := families.familyOf
  familySize := families.familySize
  familySize_pos := families.familySize_pos
  familyOrder := families.familyOrder
  familyPos := families.familyPosition
  familyPos_spec := families.familyPosition_spec
  familyOf_order := families.familyOf_order
  familyOrder_inj := families.familyOrder_inj
  familyOrder_reps := families.familyOrder_reps
  diameter := fun a=>(ownerPreparedBundle data hmst locals a).diameter
  diameter_nonneg := fun a=>by
    rw [(ownerPreparedBundle data hmst locals a).diameter_eq]
    exact atomTreeWeight_nonneg D cert _
  diameter_eq := fun a=>(ownerPreparedBundle data hmst locals a).diameter_eq
  gap := fun f i=>(gaps f).denote data families i
  gap_nonneg := fun f i=>by
    rw [(gaps f).denote_eq]
    dsimp only [familyGap]
    split_ifs
    · exact D_T_nonneg _ _ _
    · exact le_rfl
  gap_eq := fun f i=>(gaps f).denote_eq data families i
  width := fun f=>(headers.get data families f).width
  width_pos := fun f=>by
    rw [ownerHeader_width data hmst families headers f]
    exact familyQ_pos D cert hmst (families.familyID_mem f)
  width_eq := ownerHeader_width data hmst families headers
  localUnits_le := fun a C hC=>by
    have h := (ownerPreparedBundle data hmst locals a).units_le C hC
    rw [(ownerPreparedBundle data hmst locals a).width_eq] at h
    rw [ownerHeader_width data hmst families headers]
    exact h.trans_eq (family_atom_qVal_eq D cert (ownerFamily_atom_member data hmst families a))
  exitIndex := data.exitIndex
  markerOf := markers.markerEquiv
  markerOrder := markers.network.order
  markerOrder_perm := markers.network.order_perm
  markerOrder_topo := fun a c he=>markers.network.order_topo a c ((markers.adjacency_eq a c).mpr he)
  activations := fun _=>[]
  activation_width := by simp }

theorem assembleOwnerSchedulerIndex_c0
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert)) :
    ∀a, ((assembleOwnerSchedulerIndex data hmst locals natives families headers gaps markers).bundle a).onh.c0≤2 := by
  intro a
  exact le_of_eq (ownerPreparedBundle data hmst locals a).c0_eq

/-- The scalar semantic gap field is represented by the actual returned signed
registers, as required by the comparison--addition cost model. -/
theorem assembleOwnerSchedulerIndex_gap_representation
    (markers : OwnerSchedulerMarkerData (D := D) (cert := cert)) (f : Fin families.groups.size) (i : ℕ)
    (hi : i<(gaps f).registers.size) :
    (assembleOwnerSchedulerIndex data hmst locals natives families headers gaps markers).gap f i =
      (gaps f).registers[i].val := by
  exact dif_pos hi

end SSSP.Auxiliary
