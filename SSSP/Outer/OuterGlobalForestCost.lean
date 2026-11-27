import SSSP.Outer.OuterGlobalEvents
import SSSP.Local.ClassOrderReconstructionCost

/-! Cost composition for the actual contracted global reconstruction pass. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)

theorem buildOuterGlobalClassForest_cost
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    let terminals := buildOuterGlobalTerminals p index parts
    let events := buildOuterGlobalEvents p index parts terminals.val threshold hthreshold cuts hcuts
    let count := terminals.val.partition.size+G.n
    (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).cost ≤
      terminals.cost+events.cost+2*p.support.grid.len+119*events.val.length+
      3*count*ufB1 count+40*count+1+1100*treeQueryOverhead*(count+events.val.length+1) := by
  dsimp only
  let terminals := buildOuterGlobalTerminals p index parts
  let events := buildOuterGlobalEvents p index parts terminals.val threshold hthreshold cuts hcuts
  have hn : 1 ≤ terminals.val.partition.size+G.n := by have := G.n_pos;omega
  have hf := buildClassedJoinForest_cost events.val hn
  unfold buildOuterGlobalClassForest
  rw [Comp.bind_cost']
  simp only [Comp.cost,List.length_append]
  change terminals.cost+(events.cost+(buildClassedJoinForest events.val).cost) ≤
    terminals.cost+events.cost+2*p.support.grid.len+119*events.val.length+
      3*(terminals.val.partition.size+G.n)*ufB1 (terminals.val.partition.size+G.n)+
      40*(terminals.val.partition.size+G.n)+1+
      1100*treeQueryOverhead*(terminals.val.partition.size+G.n+events.val.length+1)
  omega

end SSSP.Outer
