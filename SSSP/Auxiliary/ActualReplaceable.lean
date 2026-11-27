import SSSP.Auxiliary.AtomGraphConstruction
import SSSP.Auxiliary.AtomLocalSetup
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical

noncomputable def replaceableUsingData {phys : Multigraph} {c : ℝ}
 (canonical : ReplaceableAtom phys c) (graph : PosGraph) (hg : graph=canonical.graph)
 (proj : Fin graph.n → Fin phys.n) (hp : ∀v,proj v=canonical.proj (hg ▸ v))
 (tree : SpanningTree graph.toMultigraph) (ht : hg ▸ tree=canonical.spanTree) :
 {atom : ReplaceableAtom phys c // atom=canonical} := by
 let actual : ReplaceableAtom phys c := {
   c_pos := canonical.c_pos
   graph := graph
   proj := proj
   edge_feasible := by
     cases hg
     change tree=canonical.spanTree at ht
     have hp' : proj=canonical.proj := funext hp
     rw [hp']
     exact canonical.edge_feasible
   spanTree := tree
   spanTree_lt_two_c := by
     cases hg
     change tree=canonical.spanTree at ht
     rw [ht]
     exact canonical.spanTree_lt_two_c
 }
 have he : actual=canonical := by
   cases hg
   change tree=canonical.spanTree at ht
   have hp' : proj=canonical.proj := funext hp
   dsimp only [actual]
   simp only [hp',ht]
 exact ⟨actual,he⟩

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def buildAtomLocalFromInput (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
 (hr : r≠auxRoot D cert)
 (input : {atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r) //
   atom=atomReplaceable D cert hmst r hr}) : Comp (AtomLocalBundle D cert hmst r hr) :=
 Comp.bind (constructLocalWithStoredSmall input.val.graph) fun res =>
 Comp.bind (capLocalHierarchy input.val res) fun cap =>
 Comp.bind (normalizeHierarchyStoredTwo cap.H cap.isAnc_root cap.c0_eq) fun normalized =>
 Comp.bind (orderChildrenStored normalized) fun ordered =>
 let pair : (a : CappedAtomHierarchy input.val) × OrderedNormalizedHierarchy a.D := ⟨cap,ordered⟩
 let output : (a : CappedAtomHierarchy (atomReplaceable D cert hmst r hr)) ×
   OrderedNormalizedHierarchy a.D := input.property ▸ pair
 Comp.pure ⟨output.1,output.2⟩

theorem buildAtomLocalFromInput_val (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
 (hr : r≠auxRoot D cert)
 (input : {atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r) //
   atom=atomReplaceable D cert hmst r hr}) :
 (buildAtomLocalFromInput hmst r hr input).val=(buildAtomLocal D cert hmst r hr).val := by
 rcases input with ⟨input,he⟩
 cases he
 rfl

theorem buildAtomLocalFromInput_cost (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
 (hr : r≠auxRoot D cert)
 (input : {atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r) //
   atom=atomReplaceable D cert hmst r hr}) :
 (buildAtomLocalFromInput hmst r hr input).cost=(buildAtomLocal D cert hmst r hr).cost := by
 rcases input with ⟨input,he⟩
 cases he
 rfl

noncomputable def buildAtomLocalWithWidth (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
 (hr : r≠auxRoot D cert) (width : ℝ) (hwidth : width=qVal D cert r)
 (input : {atom : ReplaceableAtom (auxGraph D cert).toMultigraph width //
   (hwidth ▸ atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r))=
     atomReplaceable D cert hmst r hr}) : Comp (AtomLocalBundle D cert hmst r hr) :=
 Comp.bind (constructLocalWithStoredSmall input.val.graph) fun res =>
 Comp.bind (capLocalHierarchy input.val res) fun cap =>
 Comp.bind (normalizeHierarchyStoredTwo cap.H cap.isAnc_root cap.c0_eq) fun normalized =>
 Comp.bind (orderChildrenStored normalized) fun ordered =>
 let package : (atom : ReplaceableAtom (auxGraph D cert).toMultigraph width) ×
   ((a : CappedAtomHierarchy atom) × OrderedNormalizedHierarchy a.D) := ⟨input.val,cap,ordered⟩
 let scaledPackage : (atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r)) ×
   ((a : CappedAtomHierarchy atom) × OrderedNormalizedHierarchy a.D) := hwidth ▸ package
 have he : scaledPackage.1=atomReplaceable D cert hmst r hr := by
   cases hwidth
   exact input.property
 let output : (a : CappedAtomHierarchy (atomReplaceable D cert hmst r hr)) ×
   OrderedNormalizedHierarchy a.D := he ▸ scaledPackage.2
 Comp.pure ⟨output.1,output.2⟩

theorem buildAtomLocalWithWidth_val (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
 (hr : r≠auxRoot D cert) (width : ℝ) (hwidth : width=qVal D cert r)
 (input : {atom : ReplaceableAtom (auxGraph D cert).toMultigraph width //
   (hwidth ▸ atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r))=
     atomReplaceable D cert hmst r hr}) :
 (buildAtomLocalWithWidth hmst r hr width hwidth input).val=(buildAtomLocal D cert hmst r hr).val := by
 cases hwidth
 rcases input with ⟨input,he⟩
 change input=atomReplaceable D cert hmst r hr at he
 cases he
 rfl

theorem buildAtomLocalWithWidth_cost (hmst : T.IsMST) (r : Fin (auxGraph D cert).n)
 (hr : r≠auxRoot D cert) (width : ℝ) (hwidth : width=qVal D cert r)
 (input : {atom : ReplaceableAtom (auxGraph D cert).toMultigraph width //
   (hwidth ▸ atom : ReplaceableAtom (auxGraph D cert).toMultigraph (qVal D cert r))=
     atomReplaceable D cert hmst r hr}) :
 (buildAtomLocalWithWidth hmst r hr width hwidth input).cost=(buildAtomLocal D cert hmst r hr).cost := by
 cases hwidth
 rcases input with ⟨input,he⟩
 change input=atomReplaceable D cert hmst r hr at he
 cases he
 rfl

end SSSP.Auxiliary
