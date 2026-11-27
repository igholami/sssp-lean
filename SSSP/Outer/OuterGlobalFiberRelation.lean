import SSSP.Outer.OuterGlobalJoinRecords
import SSSP.Outer.OuterInnerSources

/-! Coarse classes computed by the global terminal union pass: subthreshold
parts, plus complete nonsingleton unaligned ordinary blocks. This relation is
used only to certify the actual union-find identifiers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

noncomputable def outerGlobalCoarse (ctx : OuterGridCtx D cert hmst)
    (u v : Fin (outerStateGraph D cert hmst).N) : Prop :=
  SameOuterPart D cert hmst ctx u v ∨
    ∃(B : Fin (outerRadialParams D cert hmst).numBlocks) (ox oy : StateVertex (outerRadialParams D cert hmst)),
      2≤blockSize (outerRadialParams D cert hmst) B ∧ ¬ctx.blkAligned B ∧
      (outerStateEquiv D cert hmst).symm u=.ord ox ∧
      (outerStateEquiv D cert hmst).symm v=.ord oy ∧
      (outerRadialParams D cert hmst).blockOf ox=B ∧ (outerRadialParams D cert hmst).blockOf oy=B

 theorem sameOuterPart_ordinary_block (ctx : OuterGridCtx D cert hmst)
    {u v : Fin (outerStateGraph D cert hmst).N} (h : SameOuterPart D cert hmst ctx u v)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hu : (outerStateEquiv D cert hmst).symm u=.ord ox)
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B) :
    ∃oy,(outerStateEquiv D cert hmst).symm v=.ord oy ∧ (outerRadialParams D cert hmst).blockOf oy=B := by
  rcases h with rfl|⟨C,ox',oy,hns,hu',hv,hxC,hyC,hpath⟩
  · exact ⟨ox,hu,hxB⟩
  · have he : ox'=ox := AugState.ord.inj (hu'.symm.trans hu)
    subst ox'
    exact ⟨oy,hv,hyC.trans (hxC.symm.trans hxB)⟩

 theorem outerGlobalCoarse_refl (ctx : OuterGridCtx D cert hmst)
    (u : Fin (outerStateGraph D cert hmst).N) : outerGlobalCoarse ctx u u :=
  Or.inl (sameOuterPart_refl D cert hmst ctx u)

 theorem outerGlobalCoarse_symm (ctx : OuterGridCtx D cert hmst)
    {u v : Fin (outerStateGraph D cert hmst).N} (h : outerGlobalCoarse ctx u v) : outerGlobalCoarse ctx v u := by
  rcases h with h|⟨B,ox,oy,hns,hal,hu,hv,hxB,hyB⟩
  · exact Or.inl (sameOuterPart_symm D cert hmst ctx h)
  · exact Or.inr ⟨B,oy,ox,hns,hal,hv,hu,hyB,hxB⟩

 theorem outerGlobalCoarse_trans (ctx : OuterGridCtx D cert hmst)
    {u v w : Fin (outerStateGraph D cert hmst).N}
    (h₁ : outerGlobalCoarse ctx u v) (h₂ : outerGlobalCoarse ctx v w) : outerGlobalCoarse ctx u w := by
  rcases h₁ with h₁|⟨B,ox,oy,hns,hal,hu,hv,hxB,hyB⟩
  · rcases h₂ with h₂|⟨B,oy,oz,hns,hal,hv,hw,hyB,hzB⟩
    · exact Or.inl (sameOuterPart_trans D cert hmst ctx h₁ h₂)
    · obtain ⟨ox,hu,hxB⟩ := sameOuterPart_ordinary_block ctx (sameOuterPart_symm D cert hmst ctx h₁) B oy hv hyB
      exact Or.inr ⟨B,ox,oz,hns,hal,hu,hw,hxB,hzB⟩
  · rcases h₂ with h₂|⟨C,oy',oz,hns',hal',hv',hw,hyC,hzC⟩
    · obtain ⟨oz,hw,hzB⟩ := sameOuterPart_ordinary_block ctx h₂ B oy hv hyB
      exact Or.inr ⟨B,ox,oz,hns,hal,hu,hw,hxB,hzB⟩
    · have he : oy=oy' := AugState.ord.inj (hv.symm.trans hv')
      subst oy'
      have hBC : B=C := hyB.symm.trans hyC
      exact Or.inr ⟨B,ox,oz,hns,hal,hu,hw,hxB,hzC.trans hBC.symm⟩

variable {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

noncomputable def outerPartRepresentativeState (a : Fin parts.size) : Fin (outerStateGraph D cert hmst).N :=
  outerStateEquiv D cert hmst (index.symm (parts.representative a))

 theorem outerPartRepresentative_same (z : AugState D cert hmst) :
    SameOuterPart D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs)
      (outerPartRepresentativeState (parts:=parts) (parts.part (index z))) (outerStateEquiv D cert hmst z) := by
  have h := (parts.same_iff (parts.representative (parts.part (index z))) (index z)).mp
    (parts.representative_part (parts.part (index z)))
  simpa only [outerPartRepresentativeState,Equiv.symm_apply_apply] using h

 theorem outerGlobalTerminals_same_coarse {u v : Fin n}
    (h : terminals.stateTerminal u=terminals.stateTerminal v) :
    outerGlobalCoarse (mkOuterGridCtxOf D cert hmst p.inputs)
      (outerStateEquiv D cert hmst (index.symm u)) (outerStateEquiv D cert hmst (index.symm v)) := by
  let ctx := mkOuterGridCtxOf D cert hmst p.inputs
  let representative := outerPartRepresentativeState (parts:=parts)
  have edge : ∀a b,UFOp.union a b∈terminals.edges.map (fun edge => UFOp.union edge.1 edge.2) →
      outerGlobalCoarse ctx (representative a) (representative b) := by
    intro a b hab
    obtain ⟨pair,hpair,hpairab⟩ := List.mem_map.mp hab
    obtain ⟨rfl,rfl⟩ := UFOp.union.inj hpairab
    rw [terminals.edges_eq,readOuterGlobalPartEdges_val] at hpair
    obtain ⟨B,hB,hpair⟩ := List.mem_flatMap.mp hpair
    have hal : p.inputs.aligned B=false := by
      cases hf : p.inputs.aligned B with
      | false => rfl
      | true => simp only [hf,ite_true,List.not_mem_nil] at hpair
    simp only [hal,Bool.false_eq_true,ite_false,readOuterGlobalBlockEdges_val] at hpair
    obtain ⟨e,he,hpair⟩ := List.mem_map.mp hpair
    cases hpair
    have hcanonical : e∈(blockMST (outerRadialParams D cert hmst) B).edges := by
      rw [←List.mem_toFinset,(terminals.trees B).selected_spec,(terminals.trees B).tree_eq] at he
      exact he
    have hns := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) B e hcanonical
    have hleft := outerPartRepresentative_same (parts:=parts)
      (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val)
    have hright := outerPartRepresentative_same (parts:=parts)
      (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val)
    have hmiddle : outerGlobalCoarse ctx
        (outerStateEquiv D cert hmst (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val))
        (outerStateEquiv D cert hmst (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val)) := by
      refine Or.inr ⟨B,
        (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val,
        (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val,hns,?_,?_,?_,?_,?_⟩
      · change ¬p.inputs.aligned B=true
        simp only [hal,Bool.false_eq_true,not_false_eq_true]
      · exact Equiv.symm_apply_apply _ _
      · exact Equiv.symm_apply_apply _ _
      · exact (blockStateEquiv _ B ((blockMultigraph _ B).u e)).property
      · exact (blockStateEquiv _ B ((blockMultigraph _ B).v e)).property
    exact outerGlobalCoarse_trans ctx (Or.inl hleft)
      (outerGlobalCoarse_trans ctx hmiddle (Or.inl (sameOuterPart_symm D cert hmst ctx hright)))
  have closure : ∀a b,ufEquiv (terminals.edges.map (fun edge => UFOp.union edge.1 edge.2)) a b →
      outerGlobalCoarse ctx (representative a) (representative b) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact edge a b hab
    | refl a => exact outerGlobalCoarse_refl ctx _
    | symm a b hab ih => exact outerGlobalCoarse_symm ctx ih
    | trans a b c hab hbc ih₁ ih₂ => exact outerGlobalCoarse_trans ctx ih₁ ih₂
  have hclasses := closure _ _ ((terminals.partition.same_iff _ _).mp h)
  have hu := outerPartRepresentative_same (parts:=parts) (index.symm u)
  have hv := outerPartRepresentative_same (parts:=parts) (index.symm v)
  simp only [Equiv.apply_symm_apply] at hu hv
  exact outerGlobalCoarse_trans ctx (Or.inl (sameOuterPart_symm D cert hmst ctx hu))
    (outerGlobalCoarse_trans ctx hclasses (Or.inl hv))

end SSSP.Outer
