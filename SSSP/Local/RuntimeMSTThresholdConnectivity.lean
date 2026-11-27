import SSSP.Local.MSTThresholdConnectivity
import SSSP.Local.RuntimeTreeBlockGraph
import SSSP.Local.LocalBlockClosure

/-! Any actual runtime block MST has the same threshold connectivity as the
paper's canonical block trees. Equality of selected edge sets is unnecessary. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)
  (partition : RuntimeBlockPartition P index) (arcs : List (RadialArcRecord P))
  (ha : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k)
  (blocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialMacroFreeGraph P index arcs)
    (fun v=>partition.stateBlock v=B))

 def runtimeTreeThresholdStep (W : ℝ) (x y : StateVertex P) : Prop :=
  ∃(B : Fin partition.size) (i j : Fin (blocks B).graph.n) (e : Fin (blocks B).graph.m),
    e∈(blocks B).tree.edges ∧ (blocks B).graph.EdgeStep i j e ∧
      (blocks B).embed i=index x ∧ (blocks B).embed j=index y ∧ (blocks B).graph.w e≤W

include ha in
 theorem runtimeTreeStep_intrastate {W : ℝ} {x y : StateVertex P}
    (h : runtimeTreeThresholdStep P index partition arcs blocks W x y) :
    ∃e,P.HasArc x y (.intrastate e) ∧ G.w e≤W := by
  obtain ⟨B,i,j,e,_,hstep,hx,hy,hw⟩ := h
  have hedge := (blocks B).local_arc i j e hstep
  rw [hx,hy] at hedge
  obtain ⟨kind,hkind,hfree,hweight⟩ := (radialMacroFreeGraph_mem P index arcs ha x y _).mp hedge
  have hbX := ((blocks B).range_iff (index x)).mpr ⟨i,hx⟩
  have hbY := ((blocks B).range_iff (index y)).mpr ⟨j,hy⟩
  have hsame := (partition.same_iff x y).mp (hbX.trans hbY.symm)
  obtain ⟨edge,hk⟩ := radialInternal_macroFree_kind P hkind hfree hsame
  subst kind
  change (blocks B).graph.w e=G.w edge at hweight
  exact ⟨edge,hkind,hweight ▸ hw⟩

include ha in
 theorem intrastate_runtimeTreeConnected (W : ℝ) {x y : StateVertex P}
    (e : Fin G.m) (h : P.HasArc x y (.intrastate e)) (hw : G.w e≤W) :
    Relation.ReflTransGen (runtimeTreeThresholdStep P index partition arcs blocks W) x y := by
  let B := partition.stateBlock (index x)
  let N := blocks B
  have hxy := (partition.same_iff x y).mpr (Relation.ReflTransGen.single ⟨e,h⟩)
  have hx : partition.stateBlock (index x)=B := rfl
  have hy : partition.stateBlock (index y)=B := hxy.symm
  have hedge : (index y,G.w e)∈(radialMacroFreeGraph P index arcs).adj (index x) :=
    (radialMacroFreeGraph_mem P index arcs ha x y _).mpr ⟨.intrastate e,h,rfl,rfl⟩
  obtain ⟨i,j,edge,hi,hj,hstep,hweight⟩ := N.internal_arc (index x) (index y) (G.w e) hx hy hedge
  have path := mst_thresholdConnected_of_edge N.tree N.isMST W edge hstep (hweight ▸ hw)
  have lifted := Relation.ReflTransGen.lift (r := selectedTreeThresholdStep N.tree W)
    (p := runtimeTreeThresholdStep P index partition arcs blocks W)
    (fun v : Fin N.graph.n=>index.symm (N.embed v)) (fun a b hab => by
      obtain ⟨edge,hm,hstep,hw⟩ := hab
      exact ⟨B,a,b,edge,hm,hstep,(index.apply_symm_apply _).symm,(index.apply_symm_apply _).symm,hw⟩) i j path
  change Relation.ReflTransGen (runtimeTreeThresholdStep P index partition arcs blocks W)
    (index.symm (N.embed i)) (index.symm (N.embed j)) at lifted
  simpa only [hi,hj,index.symm_apply_apply] using lifted

include ha in
 theorem runtimeTree_thresholdConnectivity (W : ℝ) (x y : StateVertex P) :
    Relation.ReflTransGen (runtimeTreeThresholdStep P index partition arcs blocks W) x y ↔
      Relation.ReflTransGen (canonicalTreeThresholdStep P W) x y := by
  constructor
  · intro h
    apply Relation.ReflTransGen.lift' id (fun a b hab=>?_) x y h
    obtain ⟨e,he,hw⟩ := runtimeTreeStep_intrastate P index partition arcs ha blocks hab
    exact intrastate_canonicalTreeConnected P W e he hw
  · intro h
    apply Relation.ReflTransGen.lift' id (fun a b hab=>?_) x y h
    obtain ⟨w,hm,hw⟩ := hab
    obtain ⟨e,he,heq⟩ := hasArc_of_isBlockMSTEdge P hm
    exact intrastate_runtimeTreeConnected P index partition arcs ha blocks W e he (heq ▸ hw)

end SSSP.Local
