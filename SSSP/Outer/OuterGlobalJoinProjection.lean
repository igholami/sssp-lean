import SSSP.Outer.OuterGlobalJoinRecords
import SSSP.Outer.OuterInnerSources
import SSSP.Local.ClassedJoinForestStrict

/-! The computed global stream is exactly the threshold join graph after its
retained component IDs contract subthreshold parts and unaligned blocks.
Discarded tree edges become reflexive steps; every remaining join is emitted. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

noncomputable def projectedOuterJoinEdge (W : ℝ)
    (u v : Fin (terminals.partition.size+G.n)) : Prop :=
  ∃a b : OuterJoinVertex D cert hmst,OuterJoinEdge D cert hmst (fun w => w<W) a b ∧
    outerGlobalJoinIndex terminals a=u ∧ outerGlobalJoinIndex terminals b=v

variable (threshold : Fin n → WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGlobalRecord_projected (r : WeightedMergeRecord (terminals.partition.size+G.n))
    (hr : r∈((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original)) (W : ℝ) (hw : r.2.2<W) :
    projectedOuterJoinEdge terminals W r.1 r.2.1 := by
  rcases (buildOuterGlobalEvents_original_mem terminals threshold hthreshold cuts hcuts r).mp hr with
    ⟨z,w,hz,rfl⟩|⟨e,he,rfl⟩|⟨B,e,hal,he,habove,rfl⟩
  · refine ⟨.inl z,.inr ⟨D.owner (augPhys D cert hmst z),D.owner_mem_A _⟩,?_,rfl,rfl⟩
    exact (outerJoinEdge_inl_inr D cert hmst _ _ _).mpr ⟨rfl,w,hz,hw⟩
  · refine ⟨.inr ⟨D.owner (G.u e),D.owner_mem_A _⟩,.inr ⟨D.owner (G.v e),D.owner_mem_A _⟩,?_,rfl,rfl⟩
    exact ⟨e,hcuts e he,hw,Or.inl ⟨rfl,rfl⟩⟩
  · have hcanonical : e∈(blockMST (outerRadialParams D cert hmst) B).edges := by
      rw [←List.mem_toFinset,(terminals.trees B).selected_spec,(terminals.trees B).tree_eq] at he
      exact he
    refine ⟨.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val),
      .inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val),?_,rfl,rfl⟩
    exact ⟨_,⟨B,e,hcanonical,rfl,Or.inl ⟨rfl,rfl⟩⟩,hw⟩

theorem outerGlobalStrictRecords_projected (W : ℝ) {u v : Fin (terminals.partition.size+G.n)} :
    Relation.EqvGen (strictWeightedRecordEdge ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W) u v →
      Relation.EqvGen (projectedOuterJoinEdge terminals W) u v := by
  apply Relation.EqvGen.mono
  intro a b h
  obtain ⟨w,hr,hw⟩ := h
  exact outerGlobalRecord_projected terminals threshold hthreshold cuts hcuts (a,b,w) hr W hw

theorem outerGlobalBlockRecord_step (W : ℝ)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (he : e∈(terminals.trees B).selected)
    (hw : (blockMultigraph (outerRadialParams D cert hmst) B).w e<W) :
    Relation.EqvGen (strictWeightedRecordEdge ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val)))
      (outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val))) := by
  by_cases hal : p.inputs.aligned B=true
  · by_cases habove : p.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e
    · apply Relation.EqvGen.rel
      refine ⟨(blockMultigraph (outerRadialParams D cert hmst) B).w e,?_,hw⟩
      exact (buildOuterGlobalEvents_original_mem terminals threshold hthreshold cuts hcuts _).mpr
        (Or.inr (Or.inr ⟨B,e,hal,he,habove,rfl⟩))
    · have hcanonical : e∈(blockMST (outerRadialParams D cert hmst) B).edges := by
        rw [←List.mem_toFinset,(terminals.trees B).selected_spec,(terminals.trees B).tree_eq] at he
        exact he
      have hns := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) B e hcanonical
      have hpart := outerSelectedBelow_part_eq p index parts terminals.trees B hns e he (lt_of_not_ge habove)
      have hid : outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val))=
          outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val)) := by
        change Fin.castAdd G.n (terminals.partition.part (outerBlockPart p index parts B ((blockMultigraph _ B).u e)))=
          Fin.castAdd G.n (terminals.partition.part (outerBlockPart p index parts B ((blockMultigraph _ B).v e)))
        exact congrArg (fun part => Fin.castAdd G.n (terminals.partition.part part)) hpart
      rw [hid]
      exact Relation.EqvGen.refl _
  · have hf : p.inputs.aligned B=false := Bool.eq_false_iff.mpr hal
    have hid : outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val))=
        outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val)) := by
      change Fin.castAdd G.n (terminals.partition.part (outerBlockPart p index parts B ((blockMultigraph _ B).u e)))=
        Fin.castAdd G.n (terminals.partition.part (outerBlockPart p index parts B ((blockMultigraph _ B).v e)))
      exact congrArg (Fin.castAdd G.n) (terminals.unaligned_edge B hf e he)
    rw [hid]
    exact Relation.EqvGen.refl _

theorem outerJoinEdge_global_records (hcomplete : ∀e∈D.cutEdges,e∈cuts) (W : ℝ)
    {a b : OuterJoinVertex D cert hmst} (h : OuterJoinEdge D cert hmst (fun w => w<W) a b) :
    Relation.EqvGen (strictWeightedRecordEdge ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (outerGlobalJoinIndex terminals a) (outerGlobalJoinIndex terminals b) := by
  cases a with
  | inl z =>
    cases b with
    | inl y =>
      cases z <;> cases y <;> try { simp only [OuterJoinEdge] at h }
      obtain ⟨w,⟨B,e,he,hweight,hor⟩,hw⟩ := h
      have hselected : e∈(terminals.trees B).selected := by
        apply List.mem_toFinset.mp
        rw [(terminals.trees B).selected_spec,(terminals.trees B).tree_eq]
        exact he
      have hstep := outerGlobalBlockRecord_step terminals threshold hthreshold cuts hcuts W B e hselected (hweight.trans_lt hw)
      rcases hor with ⟨hu,hv⟩|⟨hu,hv⟩
      · simpa only [hu,hv] using hstep
      · exact Relation.EqvGen.symm _ _ (by simpa only [hu,hv] using hstep)
    | inr pivot =>
      obtain ⟨howner,w,htheta,hw⟩ := (outerJoinEdge_inl_inr D cert hmst _ _ _).mp h
      apply Relation.EqvGen.rel
      refine ⟨w,?_,hw⟩
      have hr := (buildOuterGlobalEvents_original_mem terminals threshold hthreshold cuts hcuts
        (outerGlobalActivationRecord terminals z w)).mpr (Or.inl ⟨z,w,htheta,rfl⟩)
      simpa only [outerGlobalActivationRecord,outerGlobalJoinIndex,howner] using hr
  | inr pivot =>
    cases b with
    | inl z =>
      apply Relation.EqvGen.symm
      obtain ⟨howner,w,htheta,hw⟩ := (outerJoinEdge_inl_inr D cert hmst _ _ _).mp
        (outerJoinEdge_symm D cert hmst h)
      apply Relation.EqvGen.rel
      refine ⟨w,?_,hw⟩
      have hr := (buildOuterGlobalEvents_original_mem terminals threshold hthreshold cuts hcuts
        (outerGlobalActivationRecord terminals z w)).mpr (Or.inl ⟨z,w,htheta,rfl⟩)
      simpa only [outerGlobalActivationRecord,outerGlobalJoinIndex,howner] using hr
    | inr other =>
      obtain ⟨e,he,hw,hor⟩ := h
      have hr := (buildOuterGlobalEvents_original_mem terminals threshold hthreshold cuts hcuts
        (outerGlobalCorridorRecord terminals e)).mpr (Or.inr (Or.inl ⟨e,hcomplete e he,rfl⟩))
      have hstep : Relation.EqvGen (strictWeightedRecordEdge ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
          (Fin.natAdd terminals.partition.size (D.owner (G.u e)))
          (Fin.natAdd terminals.partition.size (D.owner (G.v e))) :=
        Relation.EqvGen.rel _ _ ⟨G.w e,hr,hw⟩
      rcases hor with ⟨hu,hv⟩|⟨hu,hv⟩
      · simpa only [outerGlobalJoinIndex,hu,hv] using hstep
      · exact Relation.EqvGen.symm _ _ (by simpa only [outerGlobalJoinIndex,hu,hv] using hstep)

 theorem outerJoinPath_global_records (hcomplete : ∀e∈D.cutEdges,e∈cuts) (W : ℝ)
    {a b : OuterJoinVertex D cert hmst}
    (path : Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun w => w<W)) a b) :
    Relation.EqvGen (strictWeightedRecordEdge ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (outerGlobalJoinIndex terminals a) (outerGlobalJoinIndex terminals b) := by
  induction path with
  | refl => exact Relation.EqvGen.refl _
  | tail hab hbc ih =>
    exact Relation.EqvGen.trans _ _ _ ih
      (outerJoinEdge_global_records terminals threshold hthreshold cuts hcuts hcomplete W hbc)

 theorem outerGlobalRecords_projection_iff (hcomplete : ∀e∈D.cutEdges,e∈cuts) (W : ℝ)
    (u v : Fin (terminals.partition.size+G.n)) :
    Relation.EqvGen (strictWeightedRecordEdge ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W) u v ↔
      Relation.EqvGen (projectedOuterJoinEdge terminals W) u v := by
  constructor
  · exact outerGlobalStrictRecords_projected terminals threshold hthreshold cuts hcuts W
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨x,y,hjoin,hx,hy⟩ := hab
      rw [←hx,←hy]
      exact outerJoinEdge_global_records terminals threshold hthreshold cuts hcuts hcomplete W hjoin
    | refl a => exact Relation.EqvGen.refl a
    | symm a b hab ih => exact Relation.EqvGen.symm a b ih
    | trans a b c hab hbc ih₁ ih₂ => exact Relation.EqvGen.trans a b c ih₁ ih₂

 theorem outerGlobalClassForest_projected_boundary (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (i : Fin p.support.grid.len) (u v : Fin (terminals.partition.size+G.n)) :
    ((buildClassedJoinForest
      (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query u v).val <
        (p.support.grid.base i : WithTop ℝ) ↔
      Relation.EqvGen (projectedOuterJoinEdge terminals (p.support.grid.base i)) u v := by
  exact (buildClassedJoinForest_strict_boundary _ i u v).trans
    (outerGlobalRecords_projection_iff terminals threshold hthreshold cuts hcuts hcomplete _ u v)

 theorem outerZeroedSCC_global_records (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (W : ℝ) (hW : 0<W) (u v : Fin (outerStateGraph D cert hmst).N)
    (h : StateDirSCC (outerStateGraph D cert hmst)
      (fun e => zeroedOuterLen D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) e<W) u v) :
    Relation.EqvGen (strictWeightedRecordEdge ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm u)))
      (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm v))) := by
  rcases (zeroed_scc_iff_part_or_join D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) hW u v).mp h with hpart|hjoin
  · have hsame : parts.part (index ((outerStateEquiv D cert hmst).symm u))=
        parts.part (index ((outerStateEquiv D cert hmst).symm v)) := by
      apply (parts.same_iff _ _).mpr
      simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hpart
    have hid : outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm u))=
        outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm v)) :=
      congrArg (fun part => Fin.castAdd G.n (terminals.partition.part part)) hsame
    rw [hid]
    exact Relation.EqvGen.refl _
  · exact outerJoinPath_global_records terminals threshold hthreshold cuts hcuts hcomplete W hjoin

end SSSP.Outer
