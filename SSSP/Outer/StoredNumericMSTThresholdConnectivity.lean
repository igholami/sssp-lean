import SSSP.Outer.StoredNumericPartSemantics

/-! Proof-only comparison of arbitrary actual block MST choices with the paper
reference trees. No canonical identifiers or trees are executed. -/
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

theorem numericBlockEdge_geometry (B : Fin stars.blocks.size)
    (e : Fin (stars.trees B).data.graph.m) :
    ∃B0 x y edge, B=grid.paperBlock B0 ∧
      (stars.trees B).data.state ((stars.trees B).data.graph.u e)=prep.special.index (.ord x) ∧
      (stars.trees B).data.state ((stars.trees B).data.graph.v e)=prep.special.index (.ord y) ∧
      (outerRadialParams D cert hmst).blockOf x=B0 ∧
      (outerRadialParams D cert hmst).blockOf y=B0 ∧
      (outerRadialParams D cert hmst).HasArc x y (.intrastate edge) ∧
      (stars.trees B).data.graph.w e=(outerPrunedGraph D cert hmst).w edge := by
  let u := (stars.trees B).data.state ((stars.trees B).data.graph.u e)
  let v := (stars.trees B).data.state ((stars.trees B).data.graph.v e)
  have harc := stars.source.local_arc (stars.trees B).data e (Or.inl ⟨rfl,rfl⟩)
  have harc' : (prep.special.index (prep.special.index.symm v),(stars.trees B).data.graph.w e)∈
      (storedMacroFreeWeightedGraph prep.radial.state.network).adj (prep.special.index (prep.special.index.symm u)) := by
    simpa only [Equiv.apply_symm_apply] using harc
  obtain ⟨kind,hkind,hfree,hweight⟩ :=
    (storedMacroFreeWeightedGraph_mem_augmented prep.radial.state.network _ _ _).mp harc'
  have stable : stars.blocks.stateBlock u=stars.blocks.stateBlock v := by
    rw [←stars.source.part_eq]
    exact ((stars.trees B).data.state_part _).trans ((stars.trees B).data.state_part _).symm
  have same : AugInSameBlock D cert hmst (prep.special.index.symm u) (prep.special.index.symm v) := by
    apply (stars.blocks.same_iff _ _).mp
    simpa only [Equiv.apply_symm_apply] using stable
  obtain ⟨x,y,edge,hx,hy,hk,ha⟩ := augInternal_macroFree_geometry D cert hmst hkind hfree same
  have hu : u=prep.special.index (.ord x) := by
    simpa only [Equiv.apply_symm_apply] using congrArg prep.special.index hx
  have hv : v=prep.special.index (.ord y) := by
    simpa only [Equiv.apply_symm_apply] using congrArg prep.special.index hy
  have hyB : (outerRadialParams D cert hmst).blockOf y=(outerRadialParams D cert hmst).blockOf x :=
    (((outerRadialParams D cert hmst).blockOf_eq_iff x y).mpr (Relation.ReflTransGen.single ⟨edge,ha⟩)).symm
  have sourceBlock : stars.blocks.stateBlock u=B := by
    rw [←stars.source.part_eq]
    exact (stars.trees B).data.state_part _
  have hB : B=grid.paperBlock ((outerRadialParams D cert hmst).blockOf x) := by
    calc
      B=stars.blocks.stateBlock u := sourceBlock.symm
      _ = stars.blocks.stateBlock (prep.special.index (.ord x)) := by rw [hu]
      _ = columns.ordinaryBlock (prep.ordinary.packing.index x) :=
        (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) x).symm
      _ = _ := (grid.paperBlock_eq _ x rfl).symm
  refine ⟨_,x,y,edge,hB,hu,hv,rfl,hyB,ha,?_⟩
  rw [hk] at hweight
  exact hweight

 def numericBlockSelectedStep (P : ℝ→Prop) (u v : Fin prep.special.size) : Prop :=
  ∃B i j e,e∈(stars.trees B).selection.tree.edges ∧
    (stars.trees B).data.graph.EdgeStep i j e ∧
    (stars.trees B).data.state i=u ∧ (stars.trees B).data.state j=v ∧ P ((stars.trees B).data.graph.w e)

 def paperBlockSelectedStep (P : ℝ→Prop) (u v : Fin prep.special.size) : Prop :=
  ∃x y w,u=prep.special.index (.ord x) ∧ v=prep.special.index (.ord y) ∧
    IsBlockMSTEdge (outerRadialParams D cert hmst) x y w ∧ P w

 theorem intrastate_numericBlockSelectedConnected (P : ℝ→Prop)
    (down : ∀{a c : ℝ},a≤c→P c→P a)
    {x y : StateVertex (outerRadialParams D cert hmst)} (edge : Fin (outerPrunedGraph D cert hmst).m)
    (ha : (outerRadialParams D cert hmst).HasArc x y (.intrastate edge))
    (hw : P ((outerPrunedGraph D cert hmst).w edge)) :
    Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars) P)
      (prep.special.index (.ord x)) (prep.special.index (.ord y)) := by
  by_cases hxy : x=y
  · subst y; exact .refl
  let B := stars.blocks.stateBlock (prep.special.index (.ord x))
  let tree := stars.trees B
  have same : stars.blocks.stateBlock (prep.special.index (.ord x))=
      stars.blocks.stateBlock (prep.special.index (.ord y)) :=
    (stars.blocks.same_iff _ _).mpr (Relation.ReflTransGen.single ⟨x,y,edge,rfl,rfl,ha⟩)
  have arc : (prep.special.index (.ord y),(outerPrunedGraph D cert hmst).w edge)∈
      (storedMacroFreeWeightedGraph prep.radial.state.network).adj (prep.special.index (.ord x)) :=
    (storedMacroFreeWeightedGraph_mem_augmented prep.radial.state.network _ _ _).mpr
      ⟨.ord (.intrastate edge),⟨x,y,rfl,rfl,ha⟩,rfl,rfl⟩
  have hne : prep.special.index (.ord x)≠prep.special.index (.ord y) :=
    fun h =>hxy (AugState.ord.inj (prep.special.index.injective h))
  obtain ⟨i,j,e,hi,hj,hs,he⟩ := stars.source.internal_arc tree.data rfl same.symm arc hne
  have path := mst_thresholdConnected_of_edge tree.selection.tree tree.embedded.isMST
    ((outerPrunedGraph D cert hmst).w edge) e hs he.le
  have lifted := Relation.ReflTransGen.lift
    (r:=selectedTreeThresholdStep tree.selection.tree ((outerPrunedGraph D cert hmst).w edge))
    (p:=numericBlockSelectedStep (stars:=stars) P) tree.data.state
    (fun a c h => by
      obtain ⟨f,hf,hstep,hweight⟩ := h
      exact ⟨B,a,c,f,hf,hstep,rfl,rfl,down hweight hw⟩) i j path
  change Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars) P) (tree.data.state i) (tree.data.state j) at lifted
  simpa only [hi,hj] using lifted

 include grid in
 theorem numericBlockSelectedStep_paperConnected (P : ℝ→Prop)
    (down : ∀{a c : ℝ},a≤c→P c→P a) {u v : Fin prep.special.size}
    (step : numericBlockSelectedStep (stars:=stars) P u v) :
    Relation.ReflTransGen (paperBlockSelectedStep (prep:=prep) P) u v := by
  obtain ⟨B,i,j,e,he,hs,hi,hj,hw⟩ := step
  obtain ⟨B0,x,y,edge,hB,hx,hy,hxB,hyB,ha,hweight⟩ := numericBlockEdge_geometry grid B e
  have direct := intrastate_canonicalTreeConnected (outerRadialParams D cert hmst)
    ((stars.trees B).data.graph.w e) edge ha hweight.symm.le
  have liftPath : ∀{a c : StateVertex (outerRadialParams D cert hmst)},
      Relation.ReflTransGen
        (canonicalTreeThresholdStep (outerRadialParams D cert hmst) ((stars.trees B).data.graph.w e)) a c →
      Relation.ReflTransGen (paperBlockSelectedStep (prep:=prep) P)
        (prep.special.index (.ord a)) (prep.special.index (.ord c)) := by
    intro a c path
    exact Relation.ReflTransGen.lift
      (fun z =>prep.special.index (.ord z))
      (fun a c h =>by
        obtain ⟨w,hedge,hle⟩ := h
        exact ⟨a,c,w,rfl,rfl,hedge,down hle hw⟩) a c path
  have d := liftPath direct
  rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have ui : u=prep.special.index (.ord x) := hi.symm.trans (hu ▸ hx)
    have vi : v=prep.special.index (.ord y) := hj.symm.trans (hv ▸ hy)
    simpa only [ui,vi] using d
  · have reverseArc := (outerRadialParams D cert hmst).hasArc_intrastate_symm ha
    have rev := intrastate_canonicalTreeConnected (outerRadialParams D cert hmst)
      ((stars.trees B).data.graph.w e) edge reverseArc hweight.symm.le
    have ui : u=prep.special.index (.ord y) := hi.symm.trans (hv ▸ hy)
    have vi : v=prep.special.index (.ord x) := hj.symm.trans (hu ▸ hx)
    simpa only [ui,vi] using liftPath rev

 include grid in
 theorem numericBlockSelectedConnected_iff (P : ℝ→Prop)
    (down : ∀{a c : ℝ},a≤c→P c→P a) (u v : Fin prep.special.size) :
    Relation.ReflTransGen (numericBlockSelectedStep (stars:=stars) P) u v ↔
      Relation.ReflTransGen (paperBlockSelectedStep (prep:=prep) P) u v := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.trans (numericBlockSelectedStep_paperConnected grid P down step)
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨x,y,w,hx,hy,hedge,hw⟩ := step
      obtain ⟨e,ha,he⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hedge
      have h := intrastate_numericBlockSelectedConnected (stars:=stars) P down e ha (he ▸ hw)
      exact ih.trans (by simpa only [hx,hy] using h)

end SSSP.Outer
