import SSSP.Outer.OuterInnerOriginalEdges
import SSSP.Outer.OuterInnerPartFibers

/-! Original inner records lift to genuine joins through the actual computed
part fibers. The only threshold condition is the proved block cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

 def outerInnerActive (W : ℝ) (z : AugState D cert hmst) : Prop :=
  ∃(B : Fin (outerRadialParams D cert hmst).numBlocks) (ox : StateVertex (outerRadialParams D cert hmst)),
    z=.ord ox ∧ (outerRadialParams D cert hmst).blockOf ox=B ∧ p.inputs.cutoff B≤W

 theorem outerInnerPart_active_fiber (W : ℝ) (x y : AugState D cert hmst)
    (active : outerInnerActive (p:=p) W x) (same : parts.part (index x)=parts.part (index y)) :
    outerInnerActive (p:=p) W y ∧ OuterJoinConnected D cert hmst (fun w => w<W) x y := by
  obtain ⟨B,ox,rfl,hxB,hcut⟩ := active
  have hsame := (parts.same_iff (index (.ord ox)) (index y)).mp same
  simp only [Equiv.symm_apply_apply] at hsame
  obtain ⟨⟨oy,hy,hyB⟩,path⟩ := sameOuterPart_cutoff_join
    (mkOuterGridCtxOf D cert hmst p.inputs) ox hxB W hcut y hsame
  exact ⟨⟨B,oy,hy,hyB,hcut⟩,path⟩

 theorem outerInnerOriginalRecord_active_edge
    (out : OuterInnerForest p index parts terminals.trees) (r : WeightedMergeRecord parts.size)
    (hr : r∈outerInnerOriginalRecords terminals out) (W : ℝ) (hw : r.2.2<W) :
    ∃a b : AugState D cert hmst,parts.part (index a)=r.1 ∧ parts.part (index b)=r.2.1 ∧
      outerInnerActive (p:=p) W a ∧ outerInnerActive (p:=p) W b ∧
      OuterJoinConnected D cert hmst (fun w => w<W) a b := by
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hr
  have hs : e.original.2.source=r.1 := congrArg Prod.fst heq
  have ht : e.original.2.target=r.2.1 := congrArg (fun r : WeightedMergeRecord parts.size => r.2.1) heq
  have hweight : e.original.2.weight=r.2.2 := congrArg (fun r : WeightedMergeRecord parts.size => r.2.2) heq
  let B := e.original.1
  let ox := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).u e.original.2.edge)).val
  let oy := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).v e.original.2.edge)).val
  have hcut : p.inputs.cutoff B≤W := (e.original.2.above.trans_lt (hweight.trans_lt hw)).le
  have hcanonical : e.original.2.edge∈(blockMST (outerRadialParams D cert hmst) B).edges := by
    change e.original.2.edge∈(buildMST
      (blockMultigraph (outerRadialParams D cert hmst) B)
      (blockMultigraph_connected _ _) (blockSize_pos _ _)).val.edges
    rw [←(terminals.trees B).tree_eq,←(terminals.trees B).selected_spec]
    exact List.mem_toFinset.mpr e.original.2.selected
  refine ⟨.ord ox,.ord oy,?_,?_,?_,?_,?_⟩
  · exact e.original.2.source_eq.symm.trans hs
  · exact e.original.2.target_eq.symm.trans ht
  · exact ⟨B,ox,rfl,(blockStateEquiv _ B ((blockMultigraph _ B).u e.original.2.edge)).property,hcut⟩
  · exact ⟨B,oy,rfl,(blockStateEquiv _ B ((blockMultigraph _ B).v e.original.2.edge)).property,hcut⟩
  · apply Relation.ReflTransGen.single
    refine ⟨_,⟨B,e.original.2.edge,hcanonical,rfl,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
    rw [←e.original.2.weight_eq]
    exact hweight.trans_lt hw

 theorem outerInnerOriginal_connected_sound
    (out : OuterInnerForest p index parts terminals.trees)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (W : ℝ) (hcut : p.inputs.cutoff B≤W)
    (y : AugState D cert hmst)
    (path : Relation.EqvGen (strictWeightedRecordEdge (outerInnerOriginalRecords terminals out) W)
      (parts.part (index (.ord ox))) (parts.part (index y))) :
    OuterJoinConnected D cert hmst (fun w => w<W) (.ord ox) y := by
  by_cases same : parts.part (index (.ord ox))=parts.part (index y)
  · have hsame := (parts.same_iff (index (.ord ox)) (index y)).mp same
    simp only [Equiv.symm_apply_apply] at hsame
    exact (sameOuterPart_cutoff_join (mkOuterGridCtxOf D cert hmst p.inputs) ox hxB W hcut y hsame).2
  · have hlift := active_projection_lift (fun z : AugState D cert hmst => parts.part (index z))
      (outerInnerActive (p:=p) W) (OuterJoinConnected D cert hmst (fun w => w<W))
      (strictWeightedRecordEdge (outerInnerOriginalRecords terminals out) W)
      (fun a b h => outerJoinConnected_symm D cert hmst h)
      (fun a b ha he => by
        obtain ⟨hb,hpath⟩ := outerInnerPart_active_fiber W a b ha he
        exact ⟨hb,Relation.ReflTransGen.single hpath⟩) (by
        intro a b hab
        obtain ⟨w,hr,hw⟩ := hab
        exact outerInnerOriginalRecord_active_edge terminals out (a,b,w) hr W hw) same path
    have hc := hlift.2.2
    clear path same hlift
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih => exact ih.trans hbc

end SSSP.Outer
