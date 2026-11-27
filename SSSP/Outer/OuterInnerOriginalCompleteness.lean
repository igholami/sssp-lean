import SSSP.Outer.OuterInnerOriginalSoundness

/-! Completeness of inner original records below a block's first attachment.
All selected MST edges are read from the actual returned selection lists. -/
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

theorem outerInnerOriginal_mst_step (out : OuterInnerForest p index parts terminals.trees)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (oa ob : StateVertex (outerRadialParams D cert hmst))
    (haB : (outerRadialParams D cert hmst).blockOf oa=B)
    (W w : ℝ) (edge : IsBlockMSTEdge (outerRadialParams D cert hmst) oa ob w) (hw : w<W) :
    Relation.EqvGen (strictWeightedRecordEdge (outerInnerOriginalRecords terminals out) W)
      (parts.part (index (.ord oa))) (parts.part (index (.ord ob))) := by
  obtain ⟨C,e,he,hweight,hor⟩ := edge
  have hCB : C=B := by
    rcases hor with ⟨hu,hv⟩|⟨hu,hv⟩
    · rw [←hu] at haB
      exact (blockStateEquiv _ C ((blockMultigraph _ C).u e)).property.symm.trans haB
    · rw [←hv] at haB
      exact (blockStateEquiv _ C ((blockMultigraph _ C).v e)).property.symm.trans haB
  have hselected : e∈(terminals.trees C).selected := by
    apply List.mem_toFinset.mp
    rw [(terminals.trees C).selected_spec,(terminals.trees C).tree_eq]
    exact he
  have hstep := outerInnerOriginal_selected_step terminals out C (by simpa only [hCB] using hal)
    (by simpa only [hCB] using hns) e hselected W (hweight.trans_lt hw)
  rcases hor with ⟨hu,hv⟩|⟨hu,hv⟩
  · simpa only [outerBlockPart,hu,hv] using hstep
  · exact Relation.EqvGen.symm _ _ (by simpa only [outerBlockPart,hu,hv] using hstep)

theorem outerInnerOriginal_connected_complete (out : OuterInnerForest p index parts terminals.trees)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) (W : ℝ)
    (noJoin : ∀z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z=B →
      ∀th : ℝ,augTheta D cert hmst (.ord z)=(th : WithTop ℝ) → ¬th<W)
    (y : AugState D cert hmst)
    (path : OuterJoinConnected D cert hmst (fun w => w<W) (.ord ox) y) :
    Relation.EqvGen (strictWeightedRecordEdge (outerInnerOriginalRecords terminals out) W)
      (parts.part (index (.ord ox))) (parts.part (index y)) := by
  let P := outerRadialParams D cert hmst
  have hgen : ∀v : OuterJoinVertex D cert hmst,
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun w => w<W)) (.inl (.ord ox)) v →
      ∃oy : StateVertex P,v=.inl (.ord oy) ∧ P.blockOf oy=B ∧
        Relation.EqvGen (strictWeightedRecordEdge (outerInnerOriginalRecords terminals out) W)
          (parts.part (index (.ord ox))) (parts.part (index (.ord oy))) := by
    intro v hv
    induction hv with
    | refl => exact ⟨ox,rfl,hxB,Relation.EqvGen.refl _⟩
    | @tail a c _ hstep ih =>
      obtain ⟨oa,rfl,hoaB,hpath⟩ := ih
      cases c with
      | inl zc =>
        cases zc with
        | ord ob =>
          obtain ⟨w,hbm,hw⟩ := hstep
          obtain ⟨i,harc,_⟩ := hasArc_of_isBlockMSTEdge P hbm
          have hsame : P.blockOf oa=P.blockOf ob :=
            (P.blockOf_eq_iff oa ob).mpr (Relation.ReflTransGen.single ⟨i,harc⟩)
          exact ⟨ob,rfl,hsame.symm.trans hoaB,Relation.EqvGen.trans _ _ _ hpath
            (outerInnerOriginal_mst_step terminals out B hal hns oa ob hoaB W w hbm hw)⟩
        | treeIn _ => simp [OuterJoinEdge] at hstep
        | treeOut _ => simp [OuterJoinEdge] at hstep
      | inr pivot =>
        obtain ⟨_,th,hth,hlw⟩ := hstep
        exact absurd hlw (noJoin oa hoaB th hth)
  obtain ⟨oy,hy,hyB,hconn⟩ := hgen (.inl y) path
  cases hy
  exact hconn

end SSSP.Outer
