import SSSP.Auxiliary.PreparedAtom
import SSSP.Auxiliary.AtomDiameterConstruction
import SSSP.Auxiliary.PhysicalRadiusRuntime
import SSSP.Auxiliary.OwnerLocalRoot
import SSSP.Evaluation.SlotDefs
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure PreparedLocalBundle (hmst : T.IsMST) (c : Fin (auxGraph D cert).n)
 (hr : c≠auxRoot D cert) where
 prepared : PreparedAtom (D := D) (cert := cert) c
 diameter : ℝ
 diameter_eq : diameter=atomTreeWeight D cert c
 width : ℝ
 width_eq : width=qVal D cert c
 bundle : AtomLocalBundle D cert hmst c hr
 bundle_eq : bundle=(buildAtomLocal D cert hmst c hr).val
 localN_pos : 1≤bundle.cap.D.N
 aux : EvalAux bundle.onh
 root : Fin bundle.onh.K
 root_mem : root∈bundle.onh.rootOrder
 root_all : ∀x,bundle.onh.forest.IsAncestor root (bundle.onh.leaf x)
 units_le : ∀u,bundle.onh.isInternal u=true → bundle.onh.nu u≤width
 c0_eq : bundle.onh.c0=2

variable (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (buckets : AtomEdgeBuckets C)

noncomputable def buildPreparedLocalBundle (hmst : T.IsMST) (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) (hr : c≠auxRoot D cert)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c)
 (values : PhysicalRadiusGridValues (D := D) (cert := cert) c) :
 Comp (PreparedLocalBundle (D := D) (cert := cert) hmst c hr) :=
 Comp.bind (buildPreparedAtom C packed buckets c hc inverse hs) fun prepared =>
 Comp.bind (buildAtomDiameter prepared) fun diameter =>
 Comp.bind (Comp.emit .arrayRead
   (⟨values.width,values.width_spec hr⟩ : {width : ℝ // width=qVal D cert c})) fun width =>
 let input := prepared.replaceableAtWidth c hmst hr width.val width.property
 let run := buildAtomLocalWithWidth hmst c hr width.val width.property input
 Comp.bind (⟨⟨run.val,buildAtomLocalWithWidth_val hmst c hr width.val width.property input⟩,run.trace⟩ :
   Comp {bundle : AtomLocalBundle D cert hmst c hr // bundle=(buildAtomLocal D cert hmst c hr).val}) fun actual =>
 let bundle := actual.val
 have hprops : NormalizedLocalBounds bundle.onh.toNormalizedHierarchy (qVal D cert c) ∧ bundle.onh.c0=2 :=
   by
     change NormalizedLocalBounds actual.val.onh.toNormalizedHierarchy (qVal D cert c) ∧ actual.val.onh.c0=2
     rw [actual.property]
     exact buildAtomLocal_properties D cert hmst c hr
 Comp.bind (buildEvalAux bundle.onh) fun aux =>
 Comp.bind (readNormalizedLocalRoot bundle.onh.toNormalizedHierarchy hprops.1.1) fun root =>
 Comp.pure {
   prepared := prepared
   diameter := diameter.val
   diameter_eq := diameter.property
   width := width.val
   width_eq := width.property
   bundle := bundle
   bundle_eq := actual.property
   localN_pos := atomLocalBundle_N_pos D cert hmst c hr bundle
   aux := aux
   root := root.val
   root_mem := root.property.1
   root_all := root.property.2
   units_le := fun u hu=>by rw [width.property]; exact hprops.1.2 u hu
   c0_eq := hprops.2
 }

end SSSP.Auxiliary
