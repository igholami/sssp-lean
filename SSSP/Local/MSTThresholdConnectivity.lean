import SSSP.Local.BlockGeometry

/-! Threshold connectivity is independent of which minimum spanning tree was
selected. These proof lemmas do not compute a canonical tree at runtime. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

 def selectedTreeThresholdStep {H : Multigraph} (tree : SpanningTree H) (W : ℝ) (x y : Fin H.n) : Prop :=
  ∃e,e∈tree.edges ∧ H.EdgeStep x y e ∧ H.w e≤W

 theorem treeWalk_thresholdConnected {H : Multigraph} (tree : SpanningTree H) (W : ℝ)
    {x y : Fin H.n} (walk : H.Walk x y) (htree : WalkUsesOnly tree.edges walk) (hw : walk.maxEdge≤W) :
    Relation.ReflTransGen (selectedTreeThresholdStep tree W) x y := by
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | cons e he rest ih =>
    exact Relation.ReflTransGen.head ⟨e,htree.1,he,(le_max_left _ _).trans hw⟩
      (ih htree.2 ((le_max_right _ _).trans hw))

 theorem mst_thresholdConnected_of_edge {H : Multigraph} (tree : SpanningTree H) (hmst : tree.IsMST)
    (W : ℝ) {x y : Fin H.n} (e : Fin H.m) (he : H.EdgeStep x y e) (hw : H.w e≤W) :
    Relation.ReflTransGen (selectedTreeThresholdStep tree W) x y :=
  treeWalk_thresholdConnected tree W (treePath tree x y) (treePath_usesOnly tree x y)
    ((mst_bottleneck_le_edge hmst he).trans hw)

 def canonicalTreeThresholdStep {G : PosGraph} (P : RadialParams G) (W : ℝ) (x y : StateVertex P) : Prop :=
  ∃w,IsBlockMSTEdge P x y w ∧ w≤W

 theorem intrastate_canonicalTreeConnected {G : PosGraph} (P : RadialParams G)
    (W : ℝ) {x y : StateVertex P} (e : Fin G.m) (ha : P.HasArc x y (.intrastate e)) (hw : G.w e≤W) :
    Relation.ReflTransGen (canonicalTreeThresholdStep P W) x y := by
  let B := P.blockOf x
  have hx : P.blockOf x=B := rfl
  have hy : P.blockOf y=B := ((P.blockOf_eq_iff x y).mpr (Relation.ReflTransGen.single ⟨e,ha⟩)).symm
  let i := (blockStateEquiv P B).symm ⟨x,hx⟩
  let j := (blockStateEquiv P B).symm ⟨y,hy⟩
  have hi : (blockStateEquiv P B i).val=x := congrArg Subtype.val ((blockStateEquiv P B).apply_symm_apply ⟨x,hx⟩)
  have hj : (blockStateEquiv P B j).val=y := congrArg Subtype.val ((blockStateEquiv P B).apply_symm_apply ⟨y,hy⟩)
  obtain ⟨edge,hstep,hweight⟩ := blockHasArc_edgeStep P B i j e (by simpa only [hi,hj] using ha)
  have hpath := mst_thresholdConnected_of_edge (blockMST P B) (blockMST_isMST P B) W edge hstep (hweight ▸ hw)
  have hlift := Relation.ReflTransGen.lift (r := selectedTreeThresholdStep (blockMST P B) W)
    (p := canonicalTreeThresholdStep P W) (fun v : Fin (blockSize P B)=>(blockStateEquiv P B v).val)
    (fun u v h => by
      obtain ⟨edge,hm,hstep,hweight⟩ := h
      refine ⟨(blockMultigraph P B).w edge,⟨B,edge,hm,rfl,?_⟩,hweight⟩
      rcases hstep with ⟨hu,hv⟩|⟨hv,hu⟩
      · exact Or.inl ⟨congrArg (fun k=>(blockStateEquiv P B k).val) hu,
          congrArg (fun k=>(blockStateEquiv P B k).val) hv⟩
      · exact Or.inr ⟨congrArg (fun k=>(blockStateEquiv P B k).val) hv,
          congrArg (fun k=>(blockStateEquiv P B k).val) hu⟩) i j hpath
  change Relation.ReflTransGen (canonicalTreeThresholdStep P W) (blockStateEquiv P B i).val
    (blockStateEquiv P B j).val at hlift
  simpa only [hi,hj] using hlift

end SSSP.Local
