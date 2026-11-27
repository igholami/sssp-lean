import SSSP.Local.SmallStoredClusters
import SSSP.Local.ComputedPhysicalLinks

/-! Actual all-arc physical links span the returned bounded-branch children. -/
set_option autoImplicit false
namespace SSSP.Local.SmallStoredForest
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} (output : SmallStoredForest G)

 theorem canonical_children_connected (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C)
    (c1 c2 : Fin output.result.size) (hp1 : output.result.forest.parent c1=some C) (hp2 : output.result.forest.parent c2=some C) :
    Relation.ReflTransGen
      (physicalChildStep (D:=singleCopyStateGraph G) output.result.forest output.result.terminalLeaf
        (buildPhysicalArcLinks (singleCopyStateGraph G)).val C (2*output.result.height C)) c1 c2 := by
  apply physicalArcLinks_children_connected (singleCopyStateGraph G) output.result.forest output.result.terminalLeaf C
    (fun e=>(singleCopyStateGraph G).len e≤output.rawLevel C) (2*output.result.height C)
    (fun _ he=>he.trans (output.rawLevel_le_height C)) ?_ ?_ ?_ c1 c2 hp1 hp2
  · intro x hx y
    exact ⟨output.threshold_cluster_closed C hnative x y hx,output.threshold_cluster_scc C x y hx⟩
  · intro s hs
    exact output.result.terminal_child C hnative s hs
  · intro c hc
    exact output.result.terminal_descendant c

 def storedSingleStateIndex (D : StateGraph G.toMultigraph) (hgraph : D=singleCopyStateGraph G) : Fin D.N≃Fin G.n := by
  have hn : D.N=G.n := congrArg StateGraph.N hgraph
  exact {
    toFun:=Fin.cast hn
    invFun:=Fin.cast hn.symm
    left_inv:=by intro x;apply Fin.ext;rfl
    right_inv:=by intro x;apply Fin.ext;rfl }

 noncomputable abbrev leafForGraph (D : StateGraph G.toMultigraph) (hgraph : D=singleCopyStateGraph G) : Fin D.N→Fin output.result.size :=
  fun x=>output.result.terminalLeaf (storedSingleStateIndex D hgraph x)

 theorem physical_children_connected (D : StateGraph G.toMultigraph) (hgraph : D=singleCopyStateGraph G)
    (C : Fin output.result.size) (hnative : ∀s,output.result.terminalLeaf s≠C)
    (c1 c2 : Fin output.result.size) (hp1 : output.result.forest.parent c1=some C) (hp2 : output.result.forest.parent c2=some C) :
    Relation.ReflTransGen
      (physicalChildStep (D:=D) output.result.forest (output.leafForGraph D hgraph)
        (buildPhysicalArcLinks D).val C (2*output.result.height C)) c1 c2 := by
  cases hgraph
  exact output.canonical_children_connected C hnative c1 c2 hp1 hp2
end SSSP.Local.SmallStoredForest
