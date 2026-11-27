import SSSP.Routing.RetainedRoutingMergeInitializationCost
import SSSP.Routing.RetainedRoutingMergePassCost

/-! Complete scalar-column merge-event execution. The result contains current
UF and parent/weight/band/selected-row columns. Forest-shape and bottleneck
refinement are separate erased obligations; no semantic forest constructor is
executed by this builder. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingMergeRunResult {capacity r count : ℕ} (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  ufCompSpan : ScalarSpan capacity
  ufNextSpan : ScalarSpan capacity
  ufSizeSpan : ScalarSpan capacity
  ufHeadSpan : ScalarSpan capacity
  ufTailSpan : ScalarSpan capacity
  nodeSpan : ScalarSpan capacity
  parentSpan : ScalarSpan capacity
  weightSpan : ScalarSpan capacity
  bandSpan : ScalarSpan capacity
  selectedSpan : ScalarSpan capacity
  after : ScalarArena capacity
  current : RoutingMergeColumns capacity r
    ([selectedSpan,bandSpan,weightSpan,parentSpan,nodeSpan,ufTailSpan,ufHeadSpan,ufSizeSpan,ufNextSpan,ufCompSpan]++live)
  bounded : ∀span∈[selectedSpan,bandSpan,weightSpan,parentSpan,nodeSpan,ufTailSpan,ufHeadSpan,ufSizeSpan,ufNextSpan,ufCompSpan]++live,
    span.limit≤after.cursor
  cursor_eq : after.cursor=before.cursor+30+13*r
  connectivity : ∃reference : SmallLargeUF r,
    SLInv (routingUFPassEdges (mergeEventEndpoints readEvent) count 0 (by omega) ∅) reference ∧current.uf.Refines reference

noncomputable def buildRoutingMergeRun {capacity r count : ℕ}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity) : Comp (RoutingMergeRunResult readEvent before live) :=by
  let initial:=Comp.invoke fun _=>buildRoutingMergeColumns r before live bounded disjoint space
  let run:=Comp.invoke fun _=>runRoutingMergePass readEvent count 0 (by omega) initial.val.current
  have correct : ∃reference : SmallLargeUF r,
      SLInv (routingUFPassEdges (mergeEventEndpoints readEvent) count 0 (by omega) ∅) reference ∧run.val.uf.Refines reference :=by
    have readerBound : ∀i,(readEvent i).cost≤∑j : Fin count,(readEvent j).cost :=by
      intro i
      exact Finset.single_le_sum (fun (j : Fin count) (_ : j∈Finset.univ)=>Nat.zero_le (readEvent j).cost)
        (Finset.mem_univ i)
    obtain ⟨reference,inv,refines,_⟩:=runRoutingMergePass_analysis readEvent _ readerBound count 0 (by omega)
      initial.val.current (slInit r) ∅ initial.val.uf_initial (slInit_inv r)
    exact ⟨reference,inv,refines⟩
  exact ⟨{
    ufCompSpan:=initial.val.ufCompSpan,ufNextSpan:=initial.val.ufNextSpan,ufSizeSpan:=initial.val.ufSizeSpan
    ufHeadSpan:=initial.val.ufHeadSpan,ufTailSpan:=initial.val.ufTailSpan,nodeSpan:=initial.val.nodeSpan
    parentSpan:=initial.val.parentSpan,weightSpan:=initial.val.weightSpan,bandSpan:=initial.val.bandSpan
    selectedSpan:=initial.val.selectedSpan,after:=initial.val.after,current:=run.val
    bounded:=initial.val.bounded,cursor_eq:=initial.val.cursor_eq,connectivity:=correct },initial.trace++run.trace⟩

 theorem buildRoutingMergeRun_cost {capacity r count : ℕ}
    (readEvent : Fin count→Comp (RoutingMergeEvent r))
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+30+13*r≤capacity)
    (B : ℕ) (body : ∀i,(readEvent i).cost≤B) :
    (buildRoutingMergeRun readEvent before live bounded disjoint space).cost≤
      130*r+169+(B+102)*count+16*(r*Nat.clog 2 (r+1)) :=by
  let initial:=buildRoutingMergeColumns r before live bounded disjoint space
  have initCost:=buildRoutingMergeColumns_cost r before live bounded disjoint space
  obtain ⟨reference,inv,refines,runCost⟩:=runRoutingMergePass_analysis readEvent B body count 0 (by omega)
    initial.val.current (slInit r) ∅ initial.val.uf_initial (slInit_inv r)
  have potentialInit : slPotential (slInit r)=r*Nat.clog 2 (r+1) :=by simp [slPotential,slInit]
  rw [potentialInit] at runCost
  unfold buildRoutingMergeRun
  simp only [Comp.invoke_val]
  dsimp only [initial] at runCost
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil]
  simp only [Comp.cost] at initCost runCost
  omega

end SSSP.Routing
