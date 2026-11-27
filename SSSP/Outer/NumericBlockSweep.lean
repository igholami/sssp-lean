import SSSP.Outer.NumericBlockBottleneckSystem
import SSSP.Outer.NumericBlockCrossEdges
import SSSP.Outer.DAGPropagation

/-! A complete numeric block-topological bottleneck sweep. Cross buckets and
order are returned by their implemented constructors; local closures consume
returned MST trees. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : WeightedDigraph} (Q : Digraph) (hdag : Q.IsDAG)
  (block : Fin G.k → Fin Q.k) (rows : List (NumericWeightedRow G.k))
  (hrows : ∀u v w,(u,v,w)∈rows ↔ (v,w)∈G.adj u)
  (trees : ∀B,EmbeddedBlockTree G (fun v => block v=B))

noncomputable def buildNumericBlockSweep (seed : Fin G.k → WithTop ℝ) : Comp (Fin G.k → WithTop ℝ) :=
  let cross := buildNumericBlockCrossEdges block rows
  let order := topoSortDAG Q hdag
  let run := (numericBlockBottleneckSystem block cross.val (by
      intro B u v w
      rw [buildNumericBlockCrossEdges_mem,hrows]) trees).sweep order.val seed
  ⟨run.val,cross.trace++order.trace++run.trace⟩

theorem buildNumericBlockSweep_correct
    (harc : ∀u v w,(v,w)∈G.adj u → block u≠block v → block v∈Q.adj (block u))
    (seed : Fin G.k → WithTop ℝ) (hn : ∀v,0≤seed v) :
    ∀v lo,lo≤(buildNumericBlockSweep Q hdag block rows hrows trees seed).val v ↔
      ∀s (p : G.Walk s v),lo≤carryBottleneck p (seed s) := by
  let order := (topoSortDAG Q hdag).val
  let cross := (buildNumericBlockCrossEdges block rows).val
  let S := numericBlockBottleneckSystem block cross (by
    intro B u v w;rw [buildNumericBlockCrossEdges_mem,hrows]) trees
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct Q hdag
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange _)
  have hsort : order.Pairwise (fun B C =>order.idxOf B<order.idxOf C) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem] using hij
  change ∀v lo,lo≤(S.sweep order seed).val v ↔ _
  apply S.sweep_correct (fun B =>order.idxOf B) _ order hsort
    (fun B =>hperm.mem_iff.mpr (List.mem_finRange B)) seed hn
  intro u v w he hne
  exact htop _ _ (harc u v w he hne)

theorem buildNumericBlockSweep_cost (seed : Fin G.k → WithTop ℝ) :
    (buildNumericBlockSweep Q hdag block rows hrows trees seed).cost ≤
      11*Q.k+8*Q.l+23*rows.length+1+106*∑B : Fin Q.k,(trees B).graph.n := by
  let cross := buildNumericBlockCrossEdges block rows
  let order := topoSortDAG Q hdag
  let S := numericBlockBottleneckSystem block cross.val (by
    intro B u v w;rw [buildNumericBlockCrossEdges_mem,hrows]) trees
  have hc := buildNumericBlockCrossEdges_cost block rows
  have hl := buildNumericBlockCrossEdges_size block rows
  have ho := topoSortDAG_cost_le Q hdag
  have hs := S.sweep_cost_all order.val (topoSortDAG_correct Q hdag).1 seed
  have hbudget : (∑B : Fin Q.k,S.closeBudget B)=106*(∑B : Fin Q.k,(trees B).graph.n)+4*Q.k := by
    change (∑B : Fin Q.k,(106*(trees B).graph.n+4))=_
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  change (S.sweep order.val seed).cost ≤ (∑B : Fin Q.k,S.closeBudget B)+
    8*(∑B : Fin Q.k,(cross.val B).length) at hs
  rw [hbudget] at hs
  change (S.sweep order.val seed).cost ≤106*(∑B : Fin Q.k,(trees B).graph.n)+4*Q.k+
    8*(∑B : Fin Q.k,(cross.val B).length) at hs
  unfold buildNumericBlockSweep
  simp only [Comp.cost,List.length_append]
  change cross.cost+order.cost+(S.sweep order.val seed).cost ≤ _
  change cross.cost ≤ _ at hc
  change order.cost ≤ _ at ho
  change (∑B : Fin Q.k,(cross.val B).length) ≤ _ at hl
  omega
end SSSP.Outer
