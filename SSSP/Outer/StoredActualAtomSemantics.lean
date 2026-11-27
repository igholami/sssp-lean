import SSSP.Outer.StoredActualAtomInput

/-! Proof-only correspondence of returned numeric atom rows with mathematical
parts. No correspondence below is read by the algorithms. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  {ctx : OuterGridCtx D cert hmst} {state : StoredAugmentedStateGraph data}
namespace StoredActualAtomInput
variable (out : StoredActualAtomInput ctx state)

noncomputable def canonicalState (_out : StoredActualAtomInput ctx state) : Fin state.graph.N ≃ Fin (outerStateGraph D cert hmst).N :=
  data.index.symm.trans (outerStateEquiv D cert hmst)

noncomputable def canonicalPart : Fin out.parts.partition.size ≃ Fin (outerNumParts D cert hmst ctx) :=
  out.parts.partition.canonicalEquiv

 theorem canonicalPart_of_state (v : Fin state.graph.N) :
    out.canonicalPart (out.input.part v)=outerPartOf D cert hmst ctx (out.canonicalState v) := by
  rw [out.part_eq]
  exact out.parts.partition.canonicalEquiv_part v

noncomputable def memberEquiv (p : Fin out.parts.partition.size) :
    {v : Fin state.graph.N //out.input.part v=p} ≃
      {v : Fin (outerStateGraph D cert hmst).N //outerPartOf D cert hmst ctx v=out.canonicalPart p} where
  toFun := fun v => ⟨out.canonicalState v.val,
    (out.canonicalPart_of_state v.val).symm.trans (congrArg out.canonicalPart v.property)⟩
  invFun := fun v => ⟨out.canonicalState.symm v.val,by
    apply out.canonicalPart.injective
    rw [out.canonicalPart_of_state,Equiv.apply_symm_apply,v.property]⟩
  left_inv := fun v => Subtype.ext (out.canonicalState.symm_apply_apply v.val)
  right_inv := fun v => Subtype.ext (out.canonicalState.apply_symm_apply v.val)

 theorem partSize_eq (p : Fin out.parts.partition.size) :
    (out.input.packing.inverse p).size=(outerPartStates D cert hmst ctx (out.canonicalPart p)).card := by
  let equiv := (out.input.vertexEquiv p).symm.trans
    ((out.memberEquiv p).trans (outerAtomVertEquiv D cert hmst ctx (out.canonicalPart p)))
  simpa only [Fintype.card_fin] using Fintype.card_congr equiv

 theorem isAtom_iff (p : Fin out.parts.partition.size) :
    2≤(out.input.packing.inverse p).size ↔ outerIsAtom D cert hmst ctx (out.canonicalPart p)=true := by
  rw [out.partSize_eq]
  simp only [outerIsAtom,decide_eq_true_eq]

 theorem atomSize_lt (p : Fin out.parts.partition.size) (hp : 2≤(out.input.packing.inverse p).size) :
    (out.input.packing.inverse p).size<b := by
  rw [out.partSize_eq]
  exact (outerAtomBlock_spec D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp)).2.2

 theorem canonical_arc (e : Fin state.graph.M) :
    ∃j : Fin (outerStateGraph D cert hmst).M,
      (outerStateGraph D cert hmst).src j=out.canonicalState (state.graph.src e) ∧
      (outerStateGraph D cert hmst).dst j=out.canonicalState (state.graph.dst e) ∧
      (outerStateGraph D cert hmst).len j=state.graph.len e := by
  let row := state.network.arcs[e.val]
  have ha := row.valid
  have hm := (mem_outerArcList_iff D cert hmst _ _ _).mpr ha
  obtain ⟨i,hi,hget⟩ := List.getElem_of_mem hm
  let j : Fin (outerStateGraph D cert hmst).M := ⟨i,hi⟩
  refine ⟨j,?_,?_,?_⟩
  · change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[i]'hi).1=
      outerStateEquiv D cert hmst (data.index.symm row.source)
    rw [hget]
  · change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[i]'hi).2.1=
      outerStateEquiv D cert hmst (data.index.symm row.target)
    rw [hget]
  · change augArcLen D cert hmst ((outerArcList D cert hmst)[i]'hi).2.2=row.length
    rw [hget]
    exact row.length_eq.symm

 theorem internal_arc_positive (p : Fin out.parts.partition.size) (e : Fin state.graph.M)
    (he : e∈out.input.arcs p) : 0<state.graph.len e := by
  obtain ⟨hs,ht,hne⟩ := out.input.arcs_sound p e he
  obtain ⟨j,hjs,hjt,hjw⟩ := out.canonical_arc e
  have hne' : (outerStateGraph D cert hmst).src j≠(outerStateGraph D cert hmst).dst j := by
    rw [hjs,hjt]
    exact fun h => hne (out.canonicalState.injective h)
  have same : SameOuterPart D cert hmst ctx
      ((outerStateGraph D cert hmst).src j) ((outerStateGraph D cert hmst).dst j) := by
    apply (outerPartOf_eq_iff D cert hmst ctx _ _).mp
    rw [hjs,hjt,←out.canonicalPart_of_state,←out.canonicalPart_of_state,hs,ht]
  obtain ⟨B,ox,oy,i,hns,hx,hy,hbx,hby,ha,hw⟩ :=
    sameOuterPart_internal_arc_isIntrastate D cert hmst ctx hne' same
  rw [←hjw,hw]
  exact (outerPrunedGraph D cert hmst).w_pos _

end StoredActualAtomInput
end SSSP.Outer
