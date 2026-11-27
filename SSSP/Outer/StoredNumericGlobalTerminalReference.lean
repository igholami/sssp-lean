import SSSP.Outer.StoredNumericForestReference
import SSSP.Outer.StoredNumericEdgeBounds
import SSSP.Outer.StoredNumericGlobalTerminalSemantics
import SSSP.Primitives.DenseComponentPartitionEquivalence

/-! Actual and reference global contraction have the same components despite
different local graph edge enumerations and MST choices. The ID equivalence is
erased; runtime endpoints keep the IDs produced by the numeric union pass. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}

 theorem StoredNumericGlobalTerminals.unaligned_states (out : StoredNumericGlobalTerminals prelude parts)
    (B : Fin stars.blocks.size) (hal : prelude.alignment.alignment.aligned B=false)
    (u v : Fin prep.special.size) (hu : stars.blocks.stateBlock u=B) (hv : stars.blocks.stateBlock v=B) :
    out.stateTerminal u=out.stateTerminal v := by
  let tree := stars.trees B
  have hup : stars.source.input.part u=B := stars.source.part_eq ▸ hu
  have hvp : stars.source.input.part v=B := stars.source.part_eq ▸ hv
  let i := tree.data.stateEquiv ⟨u,hup⟩
  let j := tree.data.stateEquiv ⟨v,hvp⟩
  have hi : tree.data.state i=u := tree.data.state_stateEquiv _
  have hj : tree.data.state j=v := tree.data.state_stateEquiv _
  have h := out.unaligned_block B hal i j
  rw [hi,hj] at h
  exact h

variable (actual : StoredNumericGlobalTerminals prelude parts)
  (paper : OuterGlobalTerminals prelude.paperPreparation prep.special.index (numericForestPaperParts prelude parts))

private theorem paper_unaligned_ordinary
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hal : prelude.paperPreparation.inputs.aligned B=false)
    (x y : StateVertex (outerRadialParams D cert hmst))
    (hx : (outerRadialParams D cert hmst).blockOf x=B) (hy : (outerRadialParams D cert hmst).blockOf y=B) :
    paper.partition.part (parts.components.part (prep.special.index (.ord x)))=
      paper.partition.part (parts.components.part (prep.special.index (.ord y))) := by
  have h := paper.unaligned_block B hal
    ((blockStateEquiv _ B).symm ⟨x,hx⟩) ((blockStateEquiv _ B).symm ⟨y,hy⟩)
  simpa only [outerBlockPart,numericForestPaperParts_part,Equiv.apply_symm_apply] using h

 theorem numericGlobalEdge_paperSame {a b : Fin parts.components.size} (hm : (a,b)∈actual.edges) :
    paper.partition.part a=paper.partition.part b := by
  rw [actual.edges_eq,readNumericGlobalPartEdges_val,List.mem_flatMap] at hm
  obtain ⟨B,hB,hm⟩ := hm
  split at hm
  · simp only [List.not_mem_nil] at hm
  · rename_i hal
    have hal : prelude.alignment.alignment.aligned B=false := Bool.eq_false_iff.mpr hal
    rw [readNumericGlobalBlockEdges_val,List.mem_map] at hm
    obtain ⟨e,he,hpair⟩ := hm
    obtain ⟨ha,hb⟩ := Prod.mk.inj hpair
    obtain ⟨B0,x,y,edge,hB0,hx,hy,hxB,hyB,hArc,hw⟩ := numericBlockEdge_geometry prelude B e
    have hal0 : prelude.paperPreparation.inputs.aligned B0=false := by
      change prelude.alignment.alignment.aligned (prelude.paperBlock B0)=false
      rw [←hB0]
      exact hal
    have h := paper_unaligned_ordinary paper B0 hal0 x y hxB hyB
    rw [←hx,←hy,ha,hb] at h
    exact h

 theorem paperGlobalEdge_numericSame {a b : Fin parts.components.size} (hm : (a,b)∈paper.edges) :
    actual.partition.part a=actual.partition.part b := by
  rw [paper.edges_eq,readOuterGlobalPartEdges_val,List.mem_flatMap] at hm
  obtain ⟨B,hB,hm⟩ := hm
  split at hm
  · simp only [List.not_mem_nil] at hm
  · rename_i hal
    have hal : prelude.paperPreparation.inputs.aligned B=false := Bool.eq_false_iff.mpr hal
    rw [readOuterGlobalBlockEdges_val,List.mem_map] at hm
    obtain ⟨e,he,hpair⟩ := hm
    obtain ⟨ha,hb⟩ := Prod.mk.inj hpair
    let x := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).u e)).val
    let y := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).v e)).val
    have hxB : (outerRadialParams D cert hmst).blockOf x=B := (blockStateEquiv _ B _).property
    have hyB : (outerRadialParams D cert hmst).blockOf y=B := (blockStateEquiv _ B _).property
    have hx : stars.blocks.stateBlock (prep.special.index (.ord x))=prelude.paperBlock B :=
      (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) x).symm.trans (prelude.paperBlock_eq B x hxB).symm
    have hy : stars.blocks.stateBlock (prep.special.index (.ord y))=prelude.paperBlock B :=
      (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) y).symm.trans (prelude.paperBlock_eq B y hyB).symm
    have hal0 : prelude.alignment.alignment.aligned (prelude.paperBlock B)=false := hal
    have h := actual.unaligned_states (prelude.paperBlock B) hal0
      (prep.special.index (.ord x)) (prep.special.index (.ord y)) hx hy
    change actual.partition.part (parts.components.part (prep.special.index (.ord x)))=
      actual.partition.part (parts.components.part (prep.special.index (.ord y))) at h
    change parts.components.part (prep.special.index (.ord x))=a at ha
    change parts.components.part (prep.special.index (.ord y))=b at hb
    rw [ha,hb] at h
    exact h

 theorem numericGlobalTerminal_same_iff (a b : Fin parts.components.size) :
    actual.partition.part a=actual.partition.part b ↔ paper.partition.part a=paper.partition.part b := by
  constructor
  · intro same
    have path := (actual.partition.same_iff a b).mp same
    clear same
    induction path with
    | rel a b hab =>
      obtain ⟨pair,hm,he⟩ := List.mem_map.mp hab
      obtain ⟨rfl,rfl⟩ := UFOp.union.inj he
      exact numericGlobalEdge_paperSame actual paper hm
    | refl => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂
  · intro same
    have path := (paper.partition.same_iff a b).mp same
    clear same
    induction path with
    | rel a b hab =>
      obtain ⟨pair,hm,he⟩ := List.mem_map.mp hab
      obtain ⟨rfl,rfl⟩ := UFOp.union.inj he
      exact paperGlobalEdge_numericSame actual paper hm
    | refl => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def numericGlobalTerminalIdEquiv : Fin actual.partition.size≃Fin paper.partition.size :=
  actual.partition.idEquiv paper.partition (numericGlobalTerminal_same_iff actual paper)

 theorem numericGlobalTerminalIdEquiv_part (p : Fin parts.components.size) :
    numericGlobalTerminalIdEquiv actual paper (actual.partition.part p)=paper.partition.part p :=
  actual.partition.idEquiv_part paper.partition (numericGlobalTerminal_same_iff actual paper) p

end SSSP.Outer
