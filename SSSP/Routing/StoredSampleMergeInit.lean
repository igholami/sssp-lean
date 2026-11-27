import SSSP.Routing.StoredSampleSweepInit

/-! Materialize the union-find, component roots and all merge-node rows. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def buildStoredSampleMergeInit (t : ℕ) :
    Comp {state : KruskalState t //state=kruskalInit t} := by
  let uf := buildStoredSampleSweepInit t
  let roots := buildDependentTable (fun vertex : Fin t =>
    Comp.emit .arrayWrite (⟨vertex.val,by omega⟩ : Fin (2*t)))
  let nodes := buildDependentTable (fun _ : Fin (2*t) =>
    Comp.emitN .arrayWrite 3 ((none : Option (Fin (2*t))),(0:ℝ),(0:ℕ)))
  let state : KruskalState t := {
    uf := uf.val.val
    compRoot := roots.val
    parent := fun node =>(nodes.val node).1
    mergeWeight := fun node =>(nodes.val node).2.1
    mergeBand := fun node =>(nodes.val node).2.2
    nextNode := uf.val.val.numComps
    forestRev := [] }
  have rootsValue : roots.val=(fun vertex : Fin t =>(⟨vertex.val,by omega⟩ : Fin (2*t))) := by
    funext vertex
    exact buildDependentTable_val _ vertex
  have nodesValue : nodes.val=(fun _ : Fin (2*t) =>((none : Option (Fin (2*t))),(0:ℝ),(0:ℕ))) := by
    funext vertex
    exact buildDependentTable_val _ vertex
  have correct : state=kruskalInit t := by
    change (⟨uf.val.val,roots.val,(fun node =>(nodes.val node).1),
      (fun node =>(nodes.val node).2.1),(fun node =>(nodes.val node).2.2),uf.val.val.numComps,[]⟩ : KruskalState t)=_
    rw [uf.val.property,rootsValue,nodesValue]
    rfl
  exact ⟨⟨state,correct⟩,uf.trace++roots.trace++nodes.trace⟩

 theorem buildStoredSampleMergeInit_cost (t : ℕ) : (buildStoredSampleMergeInit t).cost=17*t+1 := by
  have roots := buildDependentTable_cost (fun vertex : Fin t =>
    Comp.emit .arrayWrite (⟨vertex.val,by omega⟩ : Fin (2*t)))
  have nodes := buildDependentTable_cost (fun _ : Fin (2*t) =>
    Comp.emitN .arrayWrite 3 ((none : Option (Fin (2*t))),(0:ℝ),(0:ℕ)))
  simp only [Comp.emit_cost,Comp.emitN_cost,List.map_const',List.length_finRange,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at roots nodes
  unfold buildStoredSampleMergeInit
  simp only [Comp.cost,List.length_append]
  change (buildStoredSampleSweepInit t).cost+
    (buildDependentTable (fun vertex : Fin t =>Comp.emit .arrayWrite (⟨vertex.val,by omega⟩ : Fin (2*t)))).cost+
    (buildDependentTable (fun _ : Fin (2*t) =>Comp.emitN .arrayWrite 3
      ((none : Option (Fin (2*t))),(0:ℝ),(0:ℕ)))).cost=_
  rw [buildStoredSampleSweepInit_cost,roots,nodes]
  omega
end SSSP.Routing
