import SSSP.Outer.StoredAugmentedOrdinaryCompleteness
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

theorem scanStoredAugmentedEnterArcs_length (tables : AuxEdgeTables D cert)
    (vertices : List (StateVertex (outerRadialParams D cert hmst))) :
    (scanStoredAugmentedEnterArcs data tables vertices).val.length≤vertices.length := by
  induction vertices with
  | nil=>rfl
  | cons z rest ih=>
    simp only [scanStoredAugmentedEnterArcs,Comp.bind_val',Comp.emit_val]
    cases (checkStoredAugmentedEnterArc data tables z).val <;>
      simp only [Comp.pure_val,Comp.emit_val,List.length_cons] <;> omega

theorem buildStoredAugmentedEnterArcs_length (tables : AuxEdgeTables D cert) :
    (buildStoredAugmentedEnterArcs data tables).val.length≤4*G.n := by
  have hl:=scanStoredAugmentedEnterArcs_length data tables
    (decodeStateCopies (outerRadialParams D cert hmst) ordinary.copies).val
  have hn:=ordinary.copies.nodup.length_le_card
  simp only [Fintype.card_fin] at hn
  change ordinary.copies.ids.length≤G.n*4 at hn
  have hd : (decodeStateCopies (outerRadialParams D cert hmst) ordinary.copies).val.length=ordinary.copies.ids.length := by
    simp only [decodeStateCopies,decodeStateCopiesAux_val,List.length_map,List.length_attach]
  rw [buildStoredAugmentedEnterArcs,Comp.bind_val']
  omega

theorem buildStoredAugmentedExitArcs_length : (buildStoredAugmentedExitArcs data).val.length≤G.n := by
  simp only [buildStoredAugmentedExitArcs,readStoredAugmentedExitArcs_val,List.length_map,List.length_attach]
  simpa only [Fintype.card_fin] using data.nonpivots_nodup.length_le_card

theorem buildStoredAugmentedTreeArcs_length (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert) :
    (buildStoredAugmentedTreeArcs data tables tree index).val.length≤2*G.n := by
  have hv:=scanStoredAugmentedTreeArcs_val data tables tree index
    (data.nonpivots.attach.map fun v=>⟨v.val,(data.nonpivots_complete v.val).mp v.property⟩)
  have he : (buildStoredAugmentedTreeArcs data tables tree index).val.length=2*data.nonpivots.length := by
    change (scanStoredAugmentedTreeArcs data tables tree index _).val.length=_
    rw [hv,List.length_flatMap]
    simp only [List.length_cons,List.length_nil,List.map_const',List.length_map,List.length_attach,
      List.sum_replicate,smul_eq_mul]
    omega
  have hn : data.nonpivots.length≤G.n := by simpa only [Fintype.card_fin] using data.nonpivots_nodup.length_le_card
  rw [he]
  exact Nat.mul_le_mul_left _ hn
end SSSP.Outer
