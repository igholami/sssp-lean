import SSSP.Outer.StoredNumericPartData
import SSSP.Local.MSTThresholdConnectivity

/-! Arbitrary MST choices in the actual materialized block graphs generate
exactly the paper's subthreshold parts. Canonical trees occur only in proof. -/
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

noncomputable abbrev numericPartOps := (buildStoredNumericPartEdges grid).val.map (fun p =>UFOp.union p.1 p.2)

 theorem numericPartSelected_mem (B : Fin stars.blocks.size) (e : Fin (stars.trees B).data.graph.m)
    (he : e∈(stars.trees B).selection.tree.edges) (hw : (stars.trees B).data.graph.w e<grid.cutoff B) :
    ((stars.trees B).data.state ((stars.trees B).data.graph.u e),
      (stars.trees B).data.state ((stars.trees B).data.graph.v e))∈(buildStoredNumericPartEdges grid).val := by
  rw [buildStoredNumericPartEdges,readNumericPartBlockList_val,List.mem_flatMap]
  refine ⟨B,List.mem_finRange _,?_⟩
  rw [readNumericSelectedPartEdges_val,List.mem_map]
  have hselected : e∈(stars.trees B).selection.selected := by
    rw [←List.mem_toFinset,(stars.trees B).selection.selected_spec]
    exact he
  exact ⟨e,List.mem_filter.mpr ⟨hselected,decide_eq_true hw⟩,rfl⟩

 theorem numericSelectedThreshold_union (B : Fin stars.blocks.size) (W : ℝ) (hW : W<grid.cutoff B)
    {i j : Fin (stars.trees B).data.graph.n}
    (step : selectedTreeThresholdStep (stars.trees B).selection.tree W i j) :
    ufEquiv (numericPartOps grid) ((stars.trees B).data.state i) ((stars.trees B).data.state j) := by
  obtain ⟨e,he,hs,hw⟩ := step
  have hmem := numericPartSelected_mem grid B e he (hw.trans_lt hW)
  have direct : ufEquiv (numericPartOps grid)
      ((stars.trees B).data.state ((stars.trees B).data.graph.u e))
      ((stars.trees B).data.state ((stars.trees B).data.graph.v e)) :=
    Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨_,hmem,rfl⟩)
  rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simpa only [hu,hv] using direct
  · have flipped : ufEquiv (numericPartOps grid)
        ((stars.trees B).data.state ((stars.trees B).data.graph.v e))
        ((stars.trees B).data.state ((stars.trees B).data.graph.u e)) := Relation.EqvGen.symm _ _ direct
    simpa only [hu,hv] using flipped

 theorem canonicalPartStep_numericUnion
    {u v : Fin (outerStateGraph D cert hmst).N} (step : OuterPartMSTStep D cert hmst grid.paperCtx u v) :
    ufEquiv (numericPartOps grid)
      (prep.special.index ((outerStateEquiv D cert hmst).symm u))
      (prep.special.index ((outerStateEquiv D cert hmst).symm v)) := by
  obtain ⟨B,x,y,w,hns,hx,hy,hxB,hedge,hw⟩ := step
  rw [hx,hy]
  by_cases hxy : x=y
  · subst y
    exact Relation.EqvGen.refl _
  obtain ⟨edge,ha,hweight⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hedge
  let actualB := grid.paperBlock B
  let tree := stars.trees actualB
  let N := tree.embedded
  have hxActual : stars.blocks.stateBlock (prep.special.index (.ord x))=actualB := by
    exact (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) x).symm.trans
      (grid.paperBlock_eq B x hxB).symm
  have hyB : (outerRadialParams D cert hmst).blockOf y=B :=
    (((outerRadialParams D cert hmst).blockOf_eq_iff x y).mpr (Relation.ReflTransGen.single ⟨edge,ha⟩)).symm.trans hxB
  have hyActual : stars.blocks.stateBlock (prep.special.index (.ord y))=actualB :=
    (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) y).symm.trans
      (grid.paperBlock_eq B y hyB).symm
  have harc : (prep.special.index (.ord y),(outerPrunedGraph D cert hmst).w edge)∈
      (storedMacroFreeWeightedGraph prep.radial.state.network).adj (prep.special.index (.ord x)) :=
    (storedMacroFreeWeightedGraph_mem_augmented prep.radial.state.network _ _ _).mpr
      ⟨.ord (.intrastate edge),⟨x,y,rfl,rfl,ha⟩,rfl,rfl⟩
  have hneq : prep.special.index (.ord x)≠prep.special.index (.ord y) :=
    fun he =>hxy (AugState.ord.inj (prep.special.index.injective he))
  obtain ⟨i,j,localEdge,hi,hj,hstep,hlocalWeight⟩ := N.internal_arc _ _ _ hxActual hyActual harc hneq
  have path := mst_thresholdConnected_of_edge N.tree N.isMST w localEdge hstep
    ((hlocalWeight.trans hweight).le)
  have strict : w<grid.cutoff actualB := by simpa only [grid.paperCtx_cutoff] using hw
  have lift : ∀{a c : Fin tree.data.graph.n},
      Relation.ReflTransGen (selectedTreeThresholdStep tree.selection.tree w) a c →
      ufEquiv (numericPartOps grid) (tree.data.state a) (tree.data.state c) := by
    intro a c reach
    induction reach with
    | refl => exact Relation.EqvGen.refl _
    | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (numericSelectedThreshold_union grid actualB w strict step)
  have hh := lift path
  change ufEquiv (numericPartOps grid) (N.embed i) (N.embed j) at hh
  simpa only [hi,hj] using hh

 theorem numericPartEdge_same {u v : Fin prep.special.size}
    (emitted : (u,v)∈(buildStoredNumericPartEdges grid).val) :
    SameOuterPart D cert hmst grid.paperCtx
      (outerStateEquiv D cert hmst (prep.special.index.symm u))
      (outerStateEquiv D cert hmst (prep.special.index.symm v)) := by
  have stable := numericPartEdge_preserves_block grid emitted
  rw [buildStoredNumericPartEdges,readNumericPartBlockList_val,List.mem_flatMap] at emitted
  obtain ⟨B,hB,he⟩ := emitted
  rw [readNumericSelectedPartEdges_val,List.mem_map] at he
  obtain ⟨e,he,hpair⟩ := he
  have strict : (stars.trees B).data.graph.w e<grid.cutoff B := of_decide_eq_true (List.mem_filter.mp he).2
  have hu := congrArg Prod.fst hpair
  have hv := congrArg Prod.snd hpair
  change (stars.trees B).data.state ((stars.trees B).data.graph.u e)=u at hu
  change (stars.trees B).data.state ((stars.trees B).data.graph.v e)=v at hv
  have hne : u≠v := by
    intro eq
    have hbad := (stars.source.input.arcs_sound B ((stars.trees B).data.arc e) ((stars.trees B).data.arc_mem e)).2.2
    apply hbad
    have hh := hu.trans (eq.trans hv.symm)
    rw [(stars.trees B).data.state_source,(stars.trees B).data.state_target] at hh
    exact hh
  have harc := stars.source.local_arc (stars.trees B).data e (Or.inl ⟨rfl,rfl⟩)
  rw [hu,hv] at harc
  have harc' : (prep.special.index (prep.special.index.symm v),(stars.trees B).data.graph.w e)∈
      (storedMacroFreeWeightedGraph prep.radial.state.network).adj (prep.special.index (prep.special.index.symm u)) := by
    simpa only [Equiv.apply_symm_apply] using harc
  obtain ⟨kind,hkind,hfree,hweight⟩ :=
    (storedMacroFreeWeightedGraph_mem_augmented prep.radial.state.network _ _ _).mp harc'
  have sameBlock : AugInSameBlock D cert hmst (prep.special.index.symm u) (prep.special.index.symm v) := by
    apply (stars.blocks.same_iff _ _).mp
    simpa only [Equiv.apply_symm_apply] using stable
  obtain ⟨x,y,edge,hx,hy,hk,ha⟩ := augInternal_macroFree_geometry D cert hmst hkind hfree sameBlock
  have hxy : x≠y := by
    intro eq
    apply hne
    apply prep.special.index.symm.injective
    rw [hx,hy,eq]
  have hyB : (outerRadialParams D cert hmst).blockOf y=(outerRadialParams D cert hmst).blockOf x :=
    (((outerRadialParams D cert hmst).blockOf_eq_iff x y).mpr (Relation.ReflTransGen.single ⟨edge,ha⟩)).symm
  have hns : 2≤blockSize (outerRadialParams D cert hmst) ((outerRadialParams D cert hmst).blockOf x) := by
    change 2≤(blockStates (outerRadialParams D cert hmst) ((outerRadialParams D cert hmst).blockOf x)).card
    have hh : 1<(blockStates (outerRadialParams D cert hmst) ((outerRadialParams D cert hmst).blockOf x)).card :=
      Finset.one_lt_card.mpr ⟨x,by simp [blockStates],y,by simp [blockStates,hyB],hxy⟩
    omega
  have huId : u=prep.special.index (.ord x) := by
    have hh := congrArg prep.special.index hx
    simpa only [Equiv.apply_symm_apply] using hh
  have sourceBlock : stars.blocks.stateBlock u=B := by rw [←hu,←stars.source.part_eq,(stars.trees B).data.state_part]
  have hBnumeric : B=grid.paperBlock ((outerRadialParams D cert hmst).blockOf x) := by
    calc
      B=stars.blocks.stateBlock u := sourceBlock.symm
      _ = stars.blocks.stateBlock (prep.special.index (.ord x)) := by rw [huId]
      _ = columns.ordinaryBlock (prep.ordinary.packing.index x) :=
        (StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) x).symm
      _ = _ := (grid.paperBlock_eq _ x rfl).symm
  rw [hk] at hweight
  change (stars.trees B).data.graph.w e=(outerPrunedGraph D cert hmst).w edge at hweight
  have hstrict : (outerPrunedGraph D cert hmst).w edge<grid.paperCtx.blkCutoff ((outerRadialParams D cert hmst).blockOf x) := by
    rw [grid.paperCtx_cutoff,←hBnumeric,←hweight]
    exact strict
  have positive := grid.paperCtx.blkCutoff_pos _ hns
  have forward : OuterDirThresholdReach D cert hmst
      (· < grid.paperCtx.blkCutoff ((outerRadialParams D cert hmst).blockOf x)) (.ord x) (.ord y) :=
    ⟨.cons (.ord (.intrastate edge)) ⟨x,y,rfl,rfl,ha⟩ (.nil _),by
      simp only [AugStateWalk.maxArcLen,augArcLen,RadialParams.arcLen]
      rw [max_eq_left ((outerPrunedGraph D cert hmst).w_nonneg edge)]
      exact hstrict⟩
  have backward : OuterDirThresholdReach D cert hmst
      (· < grid.paperCtx.blkCutoff ((outerRadialParams D cert hmst).blockOf x)) (.ord y) (.ord x) :=
    ⟨.cons (.ord (.intrastate edge)) ⟨y,x,rfl,rfl,(outerRadialParams D cert hmst).hasArc_intrastate_symm ha⟩ (.nil _),by
      simp only [AugStateWalk.maxArcLen,augArcLen,RadialParams.arcLen]
      rw [max_eq_left ((outerPrunedGraph D cert hmst).w_nonneg edge)]
      exact hstrict⟩
  have joined := (outer_threshold_join_iff_scc D cert hmst positive (fun hab hlt =>hab.trans_lt hlt) _ _).mpr ⟨forward,backward⟩
  exact Or.inr ⟨_,x,y,hns,by rw [Equiv.symm_apply_apply];exact hx,
    by rw [Equiv.symm_apply_apply];exact hy,rfl,hyB,joined⟩

 theorem numericPartUnion_iff_same (u v : Fin prep.special.size) :
    ufEquiv (numericPartOps grid) u v ↔ SameOuterPart D cert hmst grid.paperCtx
      (outerStateEquiv D cert hmst (prep.special.index.symm u))
      (outerStateEquiv D cert hmst (prep.special.index.symm v)) := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
        obtain ⟨pair,hpair,heq⟩ := List.mem_map.mp hab
        rcases pair with ⟨x,y⟩
        obtain ⟨rfl,rfl⟩ := UFOp.union.inj heq
        exact numericPartEdge_same grid hpair
    | refl => exact sameOuterPart_refl D cert hmst grid.paperCtx _
    | symm a b hab ih => exact sameOuterPart_symm D cert hmst grid.paperCtx ih
    | trans a b c hab hbc ih₁ ih₂ => exact sameOuterPart_trans D cert hmst grid.paperCtx ih₁ ih₂
  · intro h
    have reach := (sameOuterPart_iff_mstClosure D cert hmst grid.paperCtx _ _).mp h
    have lift : ∀{a c : Fin (outerStateGraph D cert hmst).N},
        Relation.ReflTransGen (OuterPartMSTStep D cert hmst grid.paperCtx) a c →
        ufEquiv (numericPartOps grid) (prep.special.index ((outerStateEquiv D cert hmst).symm a))
          (prep.special.index ((outerStateEquiv D cert hmst).symm c)) := by
      intro a c path
      induction path with
      | refl => exact Relation.EqvGen.refl _
      | tail _ step ih => exact Relation.EqvGen.trans _ _ _ ih (canonicalPartStep_numericUnion grid step)
    simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using lift reach

 theorem StoredNumericPartData.same_iff (out : StoredNumericPartData grid) (u v : Fin prep.special.size) :
    out.components.part u=out.components.part v ↔ SameOuterPart D cert hmst grid.paperCtx
      (outerStateEquiv D cert hmst (prep.special.index.symm u))
      (outerStateEquiv D cert hmst (prep.special.index.symm v)) :=
  (out.components.same_iff u v).trans (numericPartUnion_iff_same grid u v)

end SSSP.Outer
