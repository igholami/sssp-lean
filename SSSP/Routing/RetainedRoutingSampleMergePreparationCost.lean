import SSSP.Routing.RetainedRoutingSampleMergePreparation

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem buildRoutingSampleMergePreparation_cost {capacity n : ℕ} {G : PivotGraph}
    {live : List (ScalarSpan capacity)} (rows : RetainedSampleRecordColumns capacity G n live)
    (vertices : ℕ) (vertices_eq : vertices=G.t) (before : ScalarArena capacity)
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+42+4*n+13*vertices≤capacity) :
    (buildRoutingSampleMergePreparation rows vertices vertices_eq before bounded disjoint space).cost≤
      91*(n+1)*(Nat.clog 2 (n+1)+1)+(5*Nat.clog 2 (4*vertices)+172)*n+
        130*vertices+16*(vertices*Nat.clog 2 (vertices+1))+8*Nat.clog 2 (4*vertices)+216 :=by
  let sorted:=Comp.invoke fun _=>buildRetainedSampleSort rows before bounded disjoint (by omega)
  let bands:=Comp.invoke fun _=>buildRoutingSortedBands sorted.val vertices
    (by have a:=sorted.val.order.cursor_eq;have countEq:=sorted.val.count_eq;omega)
  let merged:=Comp.invoke fun _=>buildRoutingMergeRun (readRoutingSortedEvent sorted.val vertices vertices_eq bands.val)
    bands.val.bands.after _ bands.val.bands.bounded bands.val.bands.current.assignedOwned.2
    (by have a:=sorted.val.order.cursor_eq;have b:=bands.val.bands.cursor_eq;have countEq:=sorted.val.count_eq;omega)
  have hs : sorted.cost≤91*(n+1)*(Nat.clog 2 (n+1)+1)+1 :=by
    have h:=buildRetainedSampleSort_cost rows before bounded disjoint (by omega)
    dsimp only [sorted]
    rw [Comp.invoke_cost]
    omega
  have hb : bands.cost≤(5*Nat.clog 2 (4*vertices)+50)*n+8*Nat.clog 2 (4*vertices)+45 :=by
    have h:=buildRoutingSortedBands_cost sorted.val vertices
      (by have a:=sorted.val.order.cursor_eq;have countEq:=sorted.val.count_eq;omega)
    have hnorm : (buildRoutingSortedBands sorted.val vertices _).cost≤
        (5*Nat.clog 2 (4*vertices)+50)*n+8*Nat.clog 2 (4*vertices)+44 :=
      h.trans_eq (by rw [sorted.val.count_eq])
    dsimp only [bands]
    rw [Comp.invoke_cost]
    omega
  have hm : merged.cost≤130*vertices+170+122*n+16*(vertices*Nat.clog 2 (vertices+1)) :=by
    have h:=buildRoutingMergeRun_cost (readRoutingSortedEvent sorted.val vertices vertices_eq bands.val)
      bands.val.bands.after _ bands.val.bands.bounded bands.val.bands.current.assignedOwned.2
      (by have a:=sorted.val.order.cursor_eq;have b:=bands.val.bands.cursor_eq;have countEq:=sorted.val.count_eq;omega)
      20 (fun i=>le_of_eq (readRoutingSortedEvent_cost _ _ _ _ i))
    have hnorm : (buildRoutingMergeRun (readRoutingSortedEvent sorted.val vertices vertices_eq bands.val)
        bands.val.bands.after _ bands.val.bands.bounded bands.val.bands.current.assignedOwned.2 _).cost≤
        130*vertices+169+122*n+16*(vertices*Nat.clog 2 (vertices+1)) :=
      h.trans_eq (by rw [sorted.val.count_eq])
    dsimp only [merged]
    rw [Comp.invoke_cost]
    omega
  have total : (buildRoutingSampleMergePreparation rows vertices vertices_eq before bounded disjoint space).cost=
      sorted.cost+bands.cost+merged.cost :=by
    unfold buildRoutingSampleMergePreparation
    simp only [Comp.cost,List.length_append]
    rfl
  rw [total]
  have combined : (5*Nat.clog 2 (4*vertices)+172)*n=
      (5*Nat.clog 2 (4*vertices)+50)*n+122*n :=by ring
  rw [combined]
  omega

end SSSP.Routing
