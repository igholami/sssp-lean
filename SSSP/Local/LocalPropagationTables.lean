import SSSP.Local.LocalIncomingConstruction
import SSSP.Local.LocalOutgoingConstruction
import SSSP.Local.LocalStarCorrectness
import SSSP.Local.LocalStarCost
import SSSP.Outer.MaxTableConstruction

/-! All six local threshold tables are retained outputs of actual seed,
topological propagation, MST closure and pointwise-maximum computations. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

structure LocalPropagationTables {G : PosGraph} (P : RadialParams G) where
  incoming : StateVertex P → WithTop ℝ
  outgoing : StateVertex P → WithTop ℝ
  base : StateVertex P → WithTop ℝ
  starIncoming : StateVertex P → WithTop ℝ
  starOutgoing : StateVertex P → WithTop ℝ
  threshold : StateVertex P → WithTop ℝ
  incoming_eq : incoming = I_0 P
  outgoing_eq : outgoing = O_0 P
  base_eq : base = B_0 P
  starIncoming_eq : starIncoming = I_star P
  starOutgoing_eq : starOutgoing = O_star P
  threshold_eq : threshold = theta P

variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n)
  (block : StateVertex P → Fin P.numBlocks) (hblock : ∀ z, block z = P.blockOf z)
  (physical : Fin n → Fin G.n) (hphysical : ∀ i, physical i = P.statePhys (index.symm i))
  (stateBlock : Fin n → Fin P.numBlocks) (hstateBlock : ∀ i, stateBlock i = block (index.symm i))
  (arcs : List (RadialArcRecord P))
  (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
  (trees : ∀ B, SpanningTree (blockMultigraph P B)) (htrees : ∀ B, (trees B).IsMST)

noncomputable def buildLocalPropagationTables : Comp (LocalPropagationTables P) := by
  let incomingRun := buildLocalIncomingValues P block hblock arcs harcs
  let outgoingRun := buildLocalOutgoingValues P block hblock physical stateBlock arcs harcs
  let baseRun := buildCertifiedMaxTable
    (fun i => incomingRun.val (stateBlock i)) (fun i => outgoingRun.val (stateBlock i))
  let starInRun := buildLocalIncomingStarValues P index block hblock arcs harcs trees htrees
  let starOutRun := buildLocalOutgoingStarValues P index block hblock arcs harcs trees htrees
  let thresholdRun := buildCertifiedMaxTable starInRun.val starOutRun.val
  have hi : ∀ z, incomingRun.val (block z) = I_0 P z :=
    buildLocalIncomingValues_correct P block hblock arcs harcs
  have ho : ∀ z, outgoingRun.val (block z) = O_0 P z :=
    buildLocalOutgoingValues_correct P index block hblock physical hphysical stateBlock hstateBlock arcs harcs
  have hsi := buildLocalIncomingStarValues_correct P index arcs harcs block hblock trees htrees
  have hso := buildLocalOutgoingStarValues_correct P index arcs harcs block hblock trees htrees
  let output : LocalPropagationTables P := {
    incoming := fun z => incomingRun.val (block z)
    outgoing := fun z => outgoingRun.val (block z)
    base := fun z => baseRun.val.val (index z)
    starIncoming := fun z => starInRun.val (index z)
    starOutgoing := fun z => starOutRun.val (index z)
    threshold := fun z => thresholdRun.val.val (index z)
    incoming_eq := funext hi
    outgoing_eq := funext ho
    base_eq := by
      funext z
      rw [baseRun.val.property]
      have hb : stateBlock (index z) = block z := by
        rw [hstateBlock,index.symm_apply_apply]
      rw [hb,hi,ho]
      rfl
    starIncoming_eq := funext hsi
    starOutgoing_eq := funext hso
    threshold_eq := by
      funext z
      rw [thresholdRun.val.property,hsi,hso]
      rfl }
  exact ⟨output,incomingRun.trace ++ outgoingRun.trace ++ baseRun.trace ++
    starInRun.trace ++ starOutRun.trace ++ thresholdRun.trace⟩

set_option maxHeartbeats 1000000 in
 theorem buildLocalPropagationTables_cost :
    (buildLocalPropagationTables P index block hblock physical hphysical stateBlock hstateBlock
      arcs harcs trees htrees).cost ≤
      262*n + 42*P.numBlocks + 130*arcs.length + 2*G.n + 112*G.m + 10 := by
  have hi := buildLocalIncomingValues_cost P block hblock arcs harcs
  have ho := buildLocalOutgoingValues_cost P block hblock physical stateBlock arcs harcs
  have hsi := buildLocalIncomingStarValues_cost P index block hblock arcs harcs trees htrees
  have hso := buildLocalOutgoingStarValues_cost P index block hblock arcs harcs trees htrees
  have hb := buildCertifiedMaxTable_cost
    (fun i => (buildLocalIncomingValues P block hblock arcs harcs).val (stateBlock i))
    (fun i => (buildLocalOutgoingValues P block hblock physical stateBlock arcs harcs).val (stateBlock i))
  have ht := buildCertifiedMaxTable_cost
    (buildLocalIncomingStarValues P index block hblock arcs harcs trees htrees).val
    (buildLocalOutgoingStarValues P index block hblock arcs harcs trees htrees).val
  unfold buildLocalPropagationTables
  simp only [Comp.cost,List.length_append]
  change (buildLocalIncomingValues P block hblock arcs harcs).cost +
    (buildLocalOutgoingValues P block hblock physical stateBlock arcs harcs).cost +
    (buildCertifiedMaxTable
      (fun i => (buildLocalIncomingValues P block hblock arcs harcs).val (stateBlock i))
      (fun i => (buildLocalOutgoingValues P block hblock physical stateBlock arcs harcs).val (stateBlock i))).cost +
    (buildLocalIncomingStarValues P index block hblock arcs harcs trees htrees).cost +
    (buildLocalOutgoingStarValues P index block hblock arcs harcs trees htrees).cost +
    (buildCertifiedMaxTable
      (buildLocalIncomingStarValues P index block hblock arcs harcs trees htrees).val
      (buildLocalOutgoingStarValues P index block hblock arcs harcs trees htrees).val).cost ≤ _
  omega

end SSSP.Local
