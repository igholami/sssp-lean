import SSSP.Outer.OuterGlobalEventSemantics
import SSSP.Primitives.KruskalGroupedConnectivity

/-! Exact projected join records of the computed global event assembly. All
identifiers here are the retained state/part/global-terminal identifiers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

noncomputable def outerGlobalJoinIndex : OuterJoinVertex D cert hmst → Fin (terminals.partition.size+G.n)
  | .inl z => Fin.castAdd G.n (terminals.stateTerminal (index z))
  | .inr pivot => Fin.natAdd terminals.partition.size pivot.val

noncomputable def outerGlobalActivationRecord (z : AugState D cert hmst) (weight : ℝ) :
    WeightedMergeRecord (terminals.partition.size+G.n) :=
  (outerGlobalJoinIndex terminals (.inl z),
    Fin.natAdd terminals.partition.size (D.owner (augPhys D cert hmst z)),weight)

noncomputable def outerGlobalCorridorRecord (e : Fin G.m) :
    WeightedMergeRecord (terminals.partition.size+G.n) :=
  (Fin.natAdd terminals.partition.size (D.owner (G.u e)),
    Fin.natAdd terminals.partition.size (D.owner (G.v e)),G.w e)

noncomputable def outerGlobalBlockRecord (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    WeightedMergeRecord (terminals.partition.size+G.n) :=
  (outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val)),
    outerGlobalJoinIndex terminals (.inl (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val)),
    (blockMultigraph (outerRadialParams D cert hmst) B).w e)

 theorem outerActivationRecord_some_iff (threshold : Fin n → WithTop ℝ) (v : Fin n)
    (r : WeightedMergeRecord (n+G.n)) :
    outerActivationRecord (D:=D) index threshold v=some r ↔
      ∃w : ℝ,threshold v=(w : WithTop ℝ) ∧
        r=(Fin.castAdd G.n v,Fin.natAdd n (outerActivationOwner (index.symm v)),w) := by
  generalize hx : threshold v=value
  cases value using WithTop.recTopCoe with
  | top => simp [outerActivationRecord,hx]
  | coe w => simp [outerActivationRecord,hx,eq_comm]

@[simp] theorem relabelOuterActivationRecord (z : AugState D cert hmst) (weight : ℝ) :
    relabelMergeRecord (outerTerminalEndpoint terminals)
      (Fin.castAdd G.n (index z),Fin.natAdd n (outerActivationOwner z),weight)=
        outerGlobalActivationRecord terminals z weight := by
  simp only [relabelMergeRecord,outerTerminalEndpoint_state,outerTerminalEndpoint_aux,
    outerGlobalActivationRecord,outerGlobalJoinIndex,outerActivationOwner]

@[simp] theorem relabelOuterCorridorRecord (e : Fin G.m) :
    relabelMergeRecord (outerTerminalEndpoint terminals) (outerCorridorRecord (D:=D) n e)=
      outerGlobalCorridorRecord terminals e := by
  simp only [outerCorridorRecord,relabelMergeRecord,outerTerminalEndpoint_aux,outerGlobalCorridorRecord]

@[simp] theorem relabelOuterBlockRecord (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    relabelMergeRecord (outerTerminalEndpoint terminals) (outerBlockEventRecord index B e)=
      outerGlobalBlockRecord terminals B e := by
  simp only [outerBlockEventRecord,relabelMergeRecord,outerTerminalEndpoint_state,
    outerGlobalBlockRecord,outerGlobalJoinIndex]

 theorem buildOuterGlobalEvents_original_mem
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)
    (r : WeightedMergeRecord (terminals.partition.size+G.n)) :
    r∈(buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original ↔
      (∃(z : AugState D cert hmst) (w : ℝ),augTheta D cert hmst z=(w : WithTop ℝ) ∧ r=outerGlobalActivationRecord terminals z w) ∨
      (∃e∈cuts,r=outerGlobalCorridorRecord terminals e) ∨
      (∃B e,p.inputs.aligned B=true ∧ e∈(terminals.trees B).selected ∧
        p.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e ∧
          r=outerGlobalBlockRecord terminals B e) := by
  rw [buildOuterGlobalEvents_originals]
  constructor
  · intro hr
    obtain ⟨record,hm,hrecord⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hm with hm|hm
    · rcases List.mem_append.mp hm with hm|hm
      · obtain ⟨v,hv,hvrecord⟩ := List.mem_filterMap.mp hm
        obtain ⟨w,hw,rfl⟩ := (outerActivationRecord_some_iff (index:=index) threshold v record).mp hvrecord
        refine Or.inl ⟨index.symm v,w,(hthreshold v).symm.trans hw,hrecord.symm.trans ?_⟩
        simpa only [Equiv.apply_symm_apply] using relabelOuterActivationRecord terminals (index.symm v) w
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
        exact Or.inr (Or.inl ⟨e,he,hrecord.symm.trans (relabelOuterCorridorRecord terminals e)⟩)
    · obtain ⟨B,hB,hm⟩ := List.mem_flatMap.mp hm
      by_cases hal : p.inputs.aligned B=true
      · simp only [hal,ite_true] at hm
        obtain ⟨e,he,her⟩ := List.mem_filterMap.mp hm
        by_cases hw : p.inputs.cutoff B≤(blockMultigraph (outerRadialParams D cert hmst) B).w e
        · simp only [outerBlockEventAbove,hw,ite_true,Option.some.injEq] at her
          subst record
          exact Or.inr (Or.inr ⟨B,e,hal,he,hw,hrecord.symm.trans (relabelOuterBlockRecord terminals B e)⟩)
        · simp [outerBlockEventAbove,hw] at her
      · have hf : p.inputs.aligned B=false := Bool.eq_false_iff.mpr hal
        simp only [hf,Bool.false_eq_true,ite_false,List.not_mem_nil] at hm
  · rintro (⟨z,w,hz,rfl⟩|⟨e,he,rfl⟩|⟨B,e,hal,he,hw,rfl⟩)
    · apply List.mem_map.mpr
      refine ⟨(Fin.castAdd G.n (index z),Fin.natAdd n (outerActivationOwner z),w),?_,
        relabelOuterActivationRecord terminals z w⟩
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      refine ⟨index z,List.mem_finRange _,?_⟩
      apply (outerActivationRecord_some_iff (index:=index) threshold (index z) _).mpr
      refine ⟨w,?_,?_⟩
      · exact (hthreshold (index z)).trans (by simpa only [Equiv.symm_apply_apply] using hz)
      · simp only [Equiv.symm_apply_apply]
    · exact List.mem_map.mpr ⟨outerCorridorRecord (D:=D) n e,
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩)),
        relabelOuterCorridorRecord terminals e⟩
    · apply List.mem_map.mpr
      refine ⟨outerBlockEventRecord index B e,?_,relabelOuterBlockRecord terminals B e⟩
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨B,List.mem_finRange _,?_⟩
      simp only [hal,ite_true]
      exact List.mem_filterMap.mpr ⟨e,he,by simp only [outerBlockEventAbove,hw,ite_true]⟩

end SSSP.Outer
