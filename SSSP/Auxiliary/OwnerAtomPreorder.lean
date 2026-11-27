import SSSP.Auxiliary.OwnerPreorderConstruction
import SSSP.Auxiliary.AtomCatalog
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (catalog : AtomCatalog (D := D) (cert := cert))

theorem AtomCatalog.index_present_iff (v : Fin (auxGraph D cert).n) :
 catalog.packed.index v≠none ↔ v∈atomReps D cert := by
 rw [catalog.packed.index_eq]
 have h := vertexPosition_eq_none_iff catalog.vertices 0 v
 have hh : vertexPosition 0 catalog.vertices v≠none ↔ v∈catalog.vertices := by tauto
 exact hh.trans (catalog.member v)

noncomputable def testCatalogMember (v : Fin (auxGraph D cert).n) : Comp Bool :=
 Comp.bind (Comp.emit .arrayRead (catalog.packed.index v)) fun value =>
 Comp.emit .wordCmp (decide (value≠none))

theorem testCatalogMember_correct (v : Fin (auxGraph D cert).n) :
 (testCatalogMember catalog v).val=true ↔ v∈atomReps D cert := by
 simp only [testCatalogMember,Comp.bind_val',Comp.emit_val,decide_eq_true_eq]
 constructor
 · intro h; exact (catalog.index_present_iff v).mp (of_decide_eq_true h)
 · intro h; exact decide_eq_true ((catalog.index_present_iff v).mpr h)

theorem testCatalogMember_cost (v : Fin (auxGraph D cert).n) :
 (testCatalogMember catalog v).cost=2 := rfl

noncomputable def buildOwnerAtomPreorder
 (preorder : {vs : List (Fin (auxGraph D cert).n) // vs=auxPreorder D cert}) :
 Comp {vs : List (Fin (auxGraph D cert).n) //
   vs=(auxPreorder D cert).filter (fun v=>decide (v∈atomReps D cert))} :=
 let run := scanPreprocessingEdges (testCatalogMember catalog) preorder.val
 {val := ⟨run.val,by
   rw [scanPreprocessingEdges_val]
   apply Eq.trans (congrArg (fun vs : List (Fin (auxGraph D cert).n)=>
     vs.filter (fun v=>(testCatalogMember catalog v).val)) preorder.property)
   apply List.filter_congr
   intro v hv
   have ht := testCatalogMember_correct catalog v
   cases hb : (testCatalogMember catalog v).val
   · have hn : v∉atomReps D cert := fun h=>by have := ht.mpr h; simp [hb] at this
     simp [hn]
   · simp [ht.mp hb]⟩,
  trace := run.trace}

theorem buildOwnerAtomPreorder_cost
 (preorder : {vs : List (Fin (auxGraph D cert).n) // vs=auxPreorder D cert}) :
 (buildOwnerAtomPreorder catalog preorder).cost ≤ 4*(auxGraph D cert).n := by
 have h := scanPreprocessingEdges_cost (testCatalogMember catalog) preorder.val 2
   (fun v=>le_of_eq (testCatalogMember_cost catalog v))
 have hl : preorder.val.length ≤ (auxGraph D cert).n := by
   have he := congrArg List.length preorder.property
   exact he.le.trans (by simpa only [Fintype.card_fin] using (auxPreorder_nodup D cert).length_le_card)
 change (scanPreprocessingEdges (testCatalogMember catalog) preorder.val).cost ≤ _
 omega

end SSSP.Auxiliary
