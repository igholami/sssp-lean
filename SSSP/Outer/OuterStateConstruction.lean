import SSSP.Outer.OuterStateGraph
import SSSP.Outer.PreparedNumericOuterBase
import SSSP.Model.TauScaling

/-! Constructive `buildOuterStateGraphAndThreshold` (Section 8.1): the stored outer graph
preparation (pruning, radial copying, special states, augmented state graph) followed by
block discovery, block MSTs and the bottleneck sweeps. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

section OuterStateConstruction

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-! ### Constructive `buildOuterStateGraphAndThreshold` in `Comp` (`O(m + N * tau N)`) -/

/-- Bundled outer state graph and threshold-component data (Section 8.1):
the outer radial parameters (`K = 16`), exact propagation values
`I_0, O_0, B_0, I_*, O_*, theta`, and actual numeric block MSTs. -/
structure OuterStateData {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) (tables : AuxEdgeTables D cert) where
  /-- Retained edge tables, ordinary radial state graph, special owner-tree states and the
  augmented state graph, built from the stored physical tables and computed coordinates. -/
  preparation : StoredOuterGraphPreparation D cert hmst tables
  numericStars : PreparedNumericOuterStars preparation
  numericBase : PreparedNumericOuterBase preparation numericStars
  radialParams : RadialParams (outerPrunedGraph D cert hmst)
  radialParams_eq : radialParams = outerRadialParams D cert hmst
  I0 : AugState D cert hmst → WithTop ℝ
  O0 : AugState D cert hmst → WithTop ℝ
  B0 : AugState D cert hmst → WithTop ℝ
  Istar : AugState D cert hmst → WithTop ℝ
  Ostar : AugState D cert hmst → WithTop ℝ
  th : AugState D cert hmst → WithTop ℝ
  I0_eq : I0 = augI_0 D cert hmst
  O0_eq : O0 = augO_0 D cert hmst
  B0_eq : B0 = augB_0 D cert hmst
  Istar_eq : Istar = augI_star D cert hmst
  Ostar_eq : Ostar = augO_star D cert hmst
  th_eq : th = augTheta D cert hmst

/-- Constructive build of the augmented outer state graph and threshold data in `Comp`
running in deterministic `O(m + N * tau N)` operations:
1. `buildStoredOuterGraphPreparation`: radial edge deletion scan `w > J_x + J_y + d_e` on the
   stored edge records, retained edge tables, base-`16` ordinary radial copying, special
   owner-tree states and arcs, and the augmented state graph with native entries.
3. Block discovery, macro-free block DAG topological order (`O(m + N)` ops), and block MSTs
   via `buildMST` (`O(m + N * tau N)` ops).
4. Forward and reverse DAG/tree bottleneck sweeps for `I_0, O_0, B_0, I_*, O_*, theta`
   (`O(m + N)` ops). -/
noncomputable def buildOuterStateGraphAndThreshold (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    Comp (OuterStateData D cert hmst tables) :=
  let P := outerRadialParams D cert hmst
  -- 1. Stored pruning, radial copying, special states and the augmented state graph.
  Comp.bind (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc) fun prep =>
      -- Consume the retained numeric block graphs, selected trees and actual root traversals.
          Comp.bind (buildPreparedNumericOuterStars prep) fun numericStars =>
          Comp.bind (buildPreparedNumericOuterBase prep numericStars) fun numericBase =>
            let baseValues := numericBase.witnesses.view
            let starValues := numericStars.values.view
            -- The returned record only packages the traced tables above (no further work).
            Comp.mk
              { preparation := prep
                numericStars := numericStars
                numericBase := numericBase
                radialParams := P
                radialParams_eq := rfl
                I0 := baseValues.incoming
                O0 := baseValues.outgoing
                B0 := baseValues.base
                Istar := starValues.incoming
                Ostar := starValues.outgoing
                th := starValues.threshold
                I0_eq := baseValues.incoming_eq
                O0_eq := baseValues.outgoing_eq
                B0_eq := baseValues.base_eq
                Istar_eq := starValues.incoming_eq
                Ostar_eq := starValues.outgoing_eq
                th_eq := starValues.threshold_eq }
              []

/-- **Running Time of `buildOuterStateGraphAndThreshold`**: `O(m + N * tau N)` deterministic ops,
plus one operation per dictionary entry for the stored name tables. -/
theorem buildOuterStateGraphAndThreshold_cost_le_numeric (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    ((buildOuterStateGraphAndThreshold D cert hmst tables tree coordinate hc).cost : ℝ) ≤
      60000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) + (cert.dict.length : ℝ) := by
  let P := outerRadialParams D cert hmst
  have hprep := buildStoredOuterGraphPreparation_cost_le (hmst := hmst) tables tree coordinate hc
  have h4 := SSSP.Model.tau_four_mul_le G.n
  have hn1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast G.n_pos
  have hbase := buildPreparedNumericOuterBase_cost_physical (hmst := hmst) (tables := tables) tree coordinate hc
    (buildPreparedNumericOuterStars (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val).val
  have hstars := buildPreparedNumericOuterStars_cost_physical (hmst:=hmst) (tables:=tables) tree coordinate hc
  have hmk : ∀ x : OuterStateData D cert hmst tables, (Comp.mk x [] : Comp _).cost = 0 := fun _ => rfl
  unfold buildOuterStateGraphAndThreshold
  simp only [Comp.bind_cost', hmk, add_zero, Nat.cast_add]
  have ht := tau_ge_two G.n
  have hn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hmg : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have h4' : (G.n : ℝ) * tau (4 * G.n) ≤ 2 * ((G.n : ℝ) * tau G.n) := by nlinarith
  change ((buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).cost : ℝ) +
    (((buildPreparedNumericOuterStars
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val).cost : ℝ) + _) ≤ _
  nlinarith

/-- The existing public budget also bounds the retained numeric implementation. -/
theorem buildOuterStateGraphAndThreshold_cost_le (tables : AuxEdgeTables D cert)
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    ((buildOuterStateGraphAndThreshold D cert hmst tables tree coordinate hc).cost : ℝ) ≤
      300000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) + (cert.dict.length : ℝ) := by
  have h := buildOuterStateGraphAndThreshold_cost_le_numeric D cert hmst tables tree coordinate hc
  have nonnegative : (0:ℝ)≤(G.m : ℝ)+(G.n : ℝ)*tau G.n :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (tau_pos G.n).le)
  nlinarith

end OuterStateConstruction

end SSSP.Outer
