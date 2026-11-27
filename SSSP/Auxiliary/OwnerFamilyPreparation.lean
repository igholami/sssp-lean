import SSSP.Auxiliary.OwnerFamilySignedGaps
import SSSP.Auxiliary.OwnerFamilyRequests
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert)) (hmst : T.IsMST)

structure OwnerFamilyPreparation where
  topology : OwnerFamilyTopology data hmst
  headers : OwnerFamilyHeaderTable data topology
  gaps : OwnerFamilyGapTable data topology
  requests : OwnerFamilyRequestTable data topology

/-- Construct all family metadata by traversing the retained atom/group arrays.
Tree distances remain signed companion pairs in the returned gap table. -/
noncomputable def prepareOwnerFamilies
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hdiameter : ∀a,diameter a=atomTreeWeight D cert (data.catalog.rep a))
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hroot : ∀v,rootDistances v=auxR D cert v) :
    Comp (OwnerFamilyPreparation data hmst) :=
  Comp.bind (buildOwnerFamilyTopology data hmst) fun topology=>
  Comp.bind (buildOwnerFamilyHeaderTable data topology diameter hdiameter) fun headers=>
  Comp.bind (buildOwnerFamilyGapTable data topology index rootDistances hroot) fun gaps=>
  Comp.bind (buildOwnerFamilyRequestTable data topology headers) fun requests=>
    Comp.pure ⟨topology,headers,gaps,requests⟩

theorem prepareOwnerFamilies_cost
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hdiameter : ∀a,diameter a=atomTreeWeight D cert (data.catalog.rep a))
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hroot : ∀v,rootDistances v=auxR D cert v) :
    (prepareOwnerFamilies data hmst diameter hdiameter index rootDistances hroot).cost≤
      (20*treeQueryOverhead+340)*((auxGraph D cert).n+1) := by
  let topology:=(buildOwnerFamilyTopology data hmst).val
  let headers:=(buildOwnerFamilyHeaderTable data topology diameter hdiameter).val
  have ht:=buildOwnerFamilyTopology_cost data hmst
  have hh:=buildOwnerFamilyHeaderTable_cost data topology diameter hdiameter
  have hg:=buildOwnerFamilyGapTable_cost data topology index rootDistances hroot
  have hr:=buildOwnerFamilyRequestTable_cost data topology headers
  simp only [prepareOwnerFamilies,Comp.bind_cost',Comp.pure_cost]
  change (buildOwnerFamilyTopology data hmst).cost+
    ((buildOwnerFamilyHeaderTable data topology diameter hdiameter).cost+
      ((buildOwnerFamilyGapTable data topology index rootDistances hroot).cost+
        ((buildOwnerFamilyRequestTable data topology headers).cost+0)))≤_
  nlinarith
end SSSP.Auxiliary
