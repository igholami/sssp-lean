import SSSP.Local.StoredWeightedTreePreparation
import SSSP.Local.StoredReductionFilter
import SSSP.Primitives.TreeVertexPass

/-! Prepare actual rooted-tree weights, root lengths and LCA tables, then run
the reduced-edge filter on those returned tables. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} (T : SpanningTree G.toMultigraph) (root : Fin G.n)
  (edges : List (Fin G.m)) (hnd : edges.Nodup) (he : edges.toFinset=T.edges)

structure StoredReductionQueries where
  forest : RootedForest G.n
  forest_eq : forest=rootedTreeAsForest (rootedOfTree T root)
  index : TreeQueryIndex forest
  distance : Fin G.n → ℝ
  distance_eq : ∀v,distance v=D_T T root v

def StoredReductionQueries.canonicalIndex (queries : StoredReductionQueries T root) :
    TreeQueryIndex (rootedTreeAsForest (rootedOfTree T root)) := queries.forest_eq ▸ queries.index

noncomputable def buildStoredReductionQueries : Comp (StoredReductionQueries T root) := by
  let tree := buildStoredWeightedTree T root edges hnd he
  let forest := rootedTreeAsForest tree.val.forest
  let order := buildTreeParentOrder forest
  let distances := rootValuesFromOrder tree.val order.val.vertices
  let index := buildTreeQueries forest
  have hd := rootValuesFromOrder_correct tree.val order.val.vertices order.val.perm order.val.before
  exact
    { val :=
        { forest := forest
          forest_eq := congrArg rootedTreeAsForest tree.val.forest_eq
          index := index.val
          distance := distances.val.1
          distance_eq := fun v => (hd v).1 }
      trace := tree.trace++order.trace++distances.trace++index.trace }

theorem buildStoredReductionQueries_cost :
    (buildStoredReductionQueries T root edges hnd he).cost≤
      (1100*treeQueryOverhead+120)*(G.n+1) := by
  let tree := buildStoredWeightedTree T root edges hnd he
  let forest := rootedTreeAsForest tree.val.forest
  let order := buildTreeParentOrder forest
  let distances := rootValuesFromOrder tree.val order.val.vertices
  let index := buildTreeQueries forest
  have ht := buildStoredWeightedTree_cost T root edges hnd he
  have ho := buildTreeParentOrder_cost forest
  have hd := rootValuesFromOrder_cost tree.val order.val.vertices order.val.perm
  have hi := buildTreeQueries_cost_le forest
  change tree.cost≤78*G.n+3 at ht
  change order.cost≤21*G.n+1 at ho
  change distances.cost≤12*G.n+1 at hd
  change index.cost≤1100*treeQueryOverhead*(G.n+1) at hi
  unfold buildStoredReductionQueries
  simp only [Comp.cost,List.length_append]
  change tree.cost+order.cost+distances.cost+index.cost≤_
  nlinarith

noncomputable def buildComputedReducedEdges : Comp {kept : List (Fin G.m) //kept=reducedEdgeList G T} :=
  let queries := buildStoredReductionQueries T root edges hnd he
  let kept := buildStoredReductionFilter T root queries.val.canonicalIndex queries.val.distance queries.val.distance_eq
  {val:=kept.val,trace:=queries.trace++kept.trace}

theorem buildComputedReducedEdges_cost :
    (buildComputedReducedEdges T root edges hnd he).cost≤
      (1100*treeQueryOverhead+120)*(G.n+1)+(20*treeQueryOverhead+16)*G.m := by
  let queries := buildStoredReductionQueries T root edges hnd he
  have hq := buildStoredReductionQueries_cost T root edges hnd he
  have he := buildStoredReductionFilter_cost T root queries.val.canonicalIndex
    queries.val.distance queries.val.distance_eq
  unfold buildComputedReducedEdges
  simp only [Comp.cost,List.length_append]
  change queries.cost+(buildStoredReductionFilter T root queries.val.canonicalIndex
    queries.val.distance queries.val.distance_eq).cost≤_
  exact Nat.add_le_add hq he

end SSSP.Local
