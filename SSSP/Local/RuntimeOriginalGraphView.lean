import SSSP.Local.RuntimeStateGraphConstruction

/-! The reduced graph has the same vertex set and exact physical distances.
Changing this physical certificate preserves every computed state/arc array. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Evaluation SSSP.Primitives
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)

def reducedStateGraphToOriginal (D : StateGraph (reducedGraph G T).toMultigraph) :
    StateGraph G.toMultigraph where
  N := D.N
  M := D.M
  src := D.src
  dst := D.dst
  len := D.len
  len_nonneg := D.len_nonneg
  proj := D.proj
  arc_feasible := by
    intro e
    exact (reducedGraph_dist_eq G T (D.proj (D.src e)) (D.proj (D.dst e))).symm.le.trans
      (D.arc_feasible e)
  outAdj := D.outAdj
  outAdj_mem := D.outAdj_mem
  outAdj_nodup := D.outAdj_nodup
  outAdj_sum_len := D.outAdj_sum_len

def reducedStateGraphWalkToOriginal (D : StateGraph (reducedGraph G T).toMultigraph) :
    ∀{x y},D.Walk x y → (reducedStateGraphToOriginal G T D).Walk x y
  | _,_,.nil x => @StateGraph.Walk.nil _ (reducedStateGraphToOriginal G T D) x
  | _,_,.cons e hs hd rest =>
    @StateGraph.Walk.cons _ (reducedStateGraphToOriginal G T D) _ _ _ e hs hd
      (reducedStateGraphWalkToOriginal D rest)

theorem reducedStateGraphWalkToOriginal_length (D : StateGraph (reducedGraph G T).toMultigraph) :
    ∀{x y} (walk : D.Walk x y),(reducedStateGraphWalkToOriginal G T D walk).len=walk.len
  | _,_,.nil _ => rfl
  | _,_,.cons e hs hd rest => by
    simp only [reducedStateGraphWalkToOriginal,StateGraph.Walk.len]
    rw [reducedStateGraphWalkToOriginal_length D rest]
    rfl

end SSSP.Local
