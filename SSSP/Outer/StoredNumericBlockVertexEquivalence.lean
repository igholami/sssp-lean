import SSSP.Outer.StoredNumericMSTThresholdConnectivity
import SSSP.Primitives.TreeThresholdComponentCount

/-! Erased identification of materialized block vertices with the paper block.
The executed program retains its own packed indices throughout. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base)

 theorem numericBlockVertex_block {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (x : StateVertex (outerRadialParams D cert hmst)) (hx : (outerRadialParams D cert hmst).blockOf x=B) :
    stars.source.input.part (prep.special.index (.ord x))=grid.paperBlock B := by
  rw [stars.source.part_eq]
  exact (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) x).symm.trans
    (grid.paperBlock_eq B x hx).symm

noncomputable def numericBlockVertexMap (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (i : Fin (blockSize (outerRadialParams D cert hmst) B)) :
    Fin (stars.trees (grid.paperBlock B)).data.graph.n :=
  (stars.trees (grid.paperBlock B)).data.stateEquiv
    ⟨prep.special.index (.ord (blockStateEquiv _ B i).val),
      numericBlockVertex_block grid _ (blockStateEquiv _ B i).property⟩

@[simp] theorem numericBlockVertexMap_state (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (i : Fin (blockSize (outerRadialParams D cert hmst) B)) :
    (stars.trees (grid.paperBlock B)).data.state (numericBlockVertexMap grid B i)=
      prep.special.index (.ord (blockStateEquiv _ B i).val) :=
  (stars.trees (grid.paperBlock B)).data.state_stateEquiv _

noncomputable def numericBlockVertexEquiv (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    Fin (blockSize (outerRadialParams D cert hmst) B) ≃ Fin (stars.trees (grid.paperBlock B)).data.graph.n :=
  Equiv.ofBijective (numericBlockVertexMap grid B) (by
    constructor
    · intro i j equal
      have he := congrArg (stars.trees (grid.paperBlock B)).data.state equal
      rw [numericBlockVertexMap_state,numericBlockVertexMap_state] at he
      have h := AugState.ord.inj (prep.special.index.injective he)
      exact (blockStateEquiv _ B).injective (Subtype.ext h)
    · intro v
      let out := (stars.trees (grid.paperBlock B)).data
      let x0 := (grid.paperRepresentative B).val
      have h0 := numericBlockVertex_block grid x0 (grid.paperRepresentative B).property
      have hv := out.state_part v
      have same : AugInSameBlock D cert hmst (.ord x0) (prep.special.index.symm (out.state v)) := by
        apply (stars.blocks.same_iff _ _).mp
        simpa only [Equiv.apply_symm_apply,←stars.source.part_eq] using h0.trans hv.symm
      obtain ⟨x,hx,hblk⟩ := (augInSameBlock_ord_iff D cert hmst x0 _).mp same
      have hxB : (outerRadialParams D cert hmst).blockOf x=B :=
        (((outerRadialParams D cert hmst).blockOf_eq_iff x0 x).mpr hblk).symm.trans
          (grid.paperRepresentative B).property
      let i := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨x,hxB⟩
      refine ⟨i,?_⟩
      apply out.state_injective
      rw [numericBlockVertexMap_state]
      have hi : (blockStateEquiv (outerRadialParams D cert hmst) B i).val=x :=
        congrArg Subtype.val ((blockStateEquiv _ B).apply_symm_apply ⟨x,hxB⟩)
      rw [hi]
      simpa only [Equiv.apply_symm_apply] using (congrArg prep.special.index hx).symm)

@[simp] theorem numericBlockVertexEquiv_state (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (i : Fin (blockSize (outerRadialParams D cert hmst) B)) :
    (stars.trees (grid.paperBlock B)).data.state (numericBlockVertexEquiv grid B i)=
      prep.special.index (.ord (blockStateEquiv _ B i).val) := numericBlockVertexMap_state grid B i

end SSSP.Outer
