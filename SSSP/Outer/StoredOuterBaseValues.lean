import SSSP.Outer.StoredAugmentedQuotientGraph
import SSSP.Outer.StoredAugmentedBlockCost
import SSSP.Outer.StoredPrunedPosGraph

/-! The bottleneck base sweeps consume actual retained edge fields, computed
numeric augmented block IDs, and quotient adjacency built from stored arcs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}

structure StoredOuterSeedInput (D : OwnerDecomp G T b)
    (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST) where
  m : ℕ
  index : Fin m ≃ Fin (outerPrunedGraph D cert hmst).m
  m_eq : m = (outerPrunedGraph D cert hmst).m
  macroFlag : Fin m → Bool
  source : Fin m → Fin (outerPrunedGraph D cert hmst).n
  target : Fin m → Fin (outerPrunedGraph D cert hmst).n
  weight : Fin m → ℝ
  macro_eq : ∀ e, macroFlag e = (outerRadialParams D cert hmst).isMacro (index e)
  source_eq : ∀ e, source e = (outerPrunedGraph D cert hmst).u (index e)
  target_eq : ∀ e, target e = (outerPrunedGraph D cert hmst).v (index e)
  weight_eq : ∀ e, weight e = (outerPrunedGraph D cert hmst).w (index e)

noncomputable def storedOuterSeedInput {tables : AuxEdgeTables D cert}
    (edges : StoredPrunedIncidences D cert tables) : StoredOuterSeedInput D cert hmst where
  m := edges.records.size
  index := {
    toFun := Fin.cast edges.edge_size
    invFun := Fin.cast edges.edge_size.symm
    left_inv := by intro e; apply Fin.ext; rfl
    right_inv := by intro e; apply Fin.ext; rfl }
  m_eq := edges.edge_size
  macroFlag := fun e => edges.records[e.val].macroFlag
  source := fun e => edges.records[e.val].source
  target := fun e => edges.records[e.val].target
  weight := fun e => edges.records[e.val].weight
  macro_eq := fun e => congrArg StoredOuterEdge.macroFlag (edges.record_at e)
  source_eq := fun e => congrArg StoredOuterEdge.source (edges.record_at e)
  target_eq := fun e => congrArg StoredOuterEdge.target (edges.record_at e)
  weight_eq := fun e => congrArg StoredOuterEdge.weight (edges.record_at e)

theorem buildStoredMacroSeeds_correct (input : StoredOuterSeedInput D cert hmst)
    {k : ℕ} (block : Fin (outerPrunedGraph D cert hmst).n → Fin k) (B : Fin k) (lo : WithTop ℝ) :
    lo ≤ (buildMacroSeeds input.macroFlag input.source input.target block input.weight).val B ↔
      ∀ e, (outerRadialParams D cert hmst).isMacro e = true →
        (block ((outerPrunedGraph D cert hmst).u e) = B ∨
          block ((outerPrunedGraph D cert hmst).v e) = B) →
        lo ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := by
  rw [buildMacroSeeds_correct]
  constructor
  · intro h e hm he
    have hs := h (input.index.symm e)
    simp only [input.macro_eq, input.source_eq, input.target_eq, input.weight_eq,
      Equiv.apply_symm_apply] at hs
    exact hs hm he
  · intro h e hm he
    have hs := h (input.index e)
    have hm' : (outerRadialParams D cert hmst).isMacro (input.index e) = true := by
      simpa only [input.macro_eq] using hm
    have he' : block ((outerPrunedGraph D cert hmst).u (input.index e)) = B ∨
        block ((outerPrunedGraph D cert hmst).v (input.index e)) = B := by
      simpa only [input.source_eq, input.target_eq] using he
    simpa only [input.weight_eq] using hs hm' he'

variable (network : StoredAugmentedNetwork data) (partition : StoredAugmentedBlockPartition data)
  (input : StoredOuterSeedInput D cert hmst)

noncomputable def buildStoredOuterIncomingValues : Comp (Fin partition.size → WithTop ℝ) :=
  let P := outerRadialParams D cert hmst
  let block := fun v => partition.stateBlock (data.index (.ord (P.inNativeState v)))
  let seed := buildMacroSeeds input.macroFlag input.source input.target block input.weight
  let graph := buildStoredAugmentedQuotientGraph network partition
  let values := propagateDAGMin graph.val (storedAugmentedQuotientGraph_isDAG network partition) seed.val
  {val := values.val, trace := graph.trace ++ seed.trace ++ values.trace}

theorem buildStoredOuterIncomingValues_correct (z : AugState D cert hmst) :
    (buildStoredOuterIncomingValues network partition input).val (partition.stateBlock (data.index z)) =
      augI_0 D cert hmst z := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun v => partition.stateBlock (data.index (.ord (P.inNativeState v)))
  let seed := (buildMacroSeeds input.macroFlag input.source input.target block input.weight).val
  let Q := storedAugmentedQuotientGraph network partition
  let out := (propagateDAGMin Q (storedAugmentedQuotientGraph_isDAG network partition) seed).val
  change out (partition.stateBlock (data.index z)) = _
  have hp := propagateDAGMin_correct Q (storedAugmentedQuotientGraph_isDAG network partition) seed
  have hs : ∀ B lo, lo ≤ seed B ↔ ∀ e, P.isMacro e = true →
      (block (PG.u e) = B ∨ block (PG.v e) = B) → lo ≤ (PG.w e : WithTop ℝ) := by
    intro B lo
    change lo ≤ (buildMacroSeeds input.macroFlag input.source input.target block input.weight).val B ↔ _
    exact buildStoredMacroSeeds_correct input block B lo
  apply le_antisymm
  · cases hi : augI_0 D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e, h, q, hm, hmf, hwd⟩ := augI_0_attained D cert hmst hi
      have hr := (storedAugmentedQuotientGraph_augReachable network partition _ _).mpr ⟨q, hmf⟩
      have hout : out (partition.stateBlock (data.index z)) ≤ seed (block h) :=
        (hp _ _).mp (le_refl _) (block h) hr
      have hw := (hs _ _).mp hout e hm.1 (by
        rcases hm.2 with h | h
        · exact Or.inl (congrArg block h)
        · exact Or.inr (congrArg block h))
      rw [hwd] at hw
      exact hw
  · apply (hp _ _).mpr
    intro B hB
    apply (hs B _).mpr
    intro e he hends
    rcases hends with hbu | hbv
    · apply augI_0_le_of_pair D cert hmst ⟨he, Or.inl rfl⟩
      apply (storedAugmentedQuotientGraph_augReachable network partition _ _).mp
      change Q.Reachable (block (PG.u e)) (partition.stateBlock (data.index z))
      rw [hbu]; exact hB
    · apply augI_0_le_of_pair D cert hmst ⟨he, Or.inr rfl⟩
      apply (storedAugmentedQuotientGraph_augReachable network partition _ _).mp
      change Q.Reachable (block (PG.v e)) (partition.stateBlock (data.index z))
      rw [hbv]; exact hB

noncomputable def buildStoredOuterOutgoingSeeds : Comp (Fin partition.size → WithTop ℝ) :=
  Comp.bind (buildMacroSeeds input.macroFlag input.source input.target (fun x => x) input.weight) fun physical =>
    buildIndexedSeeds partition.stateBlock (fun i => match data.index.symm i with
      | .ord y => physical ((outerRadialParams D cert hmst).statePhys y)
      | .treeIn _ => ⊤
      | .treeOut _ => ⊤)

theorem buildStoredOuterOutgoingSeeds_correct (B : Fin partition.size) (lo : WithTop ℝ) :
    lo ≤ (buildStoredOuterOutgoingSeeds (data := data) partition input).val B ↔
      ∀ (e : Fin (outerPrunedGraph D cert hmst).m) (y : StateVertex (outerRadialParams D cert hmst)),
        IsMacroEndpoint (outerRadialParams D cert hmst) e ((outerRadialParams D cert hmst).statePhys y) →
        partition.stateBlock (data.index (.ord y)) = B →
        lo ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let physical := (buildMacroSeeds input.macroFlag input.source input.target (fun x => x) input.weight).val
  have hs : ∀ v lo, lo ≤ physical v ↔ ∀ e, P.isMacro e = true →
      (PG.u e = v ∨ PG.v e = v) → lo ≤ (PG.w e : WithTop ℝ) := by
    intro v lo
    change lo ≤ (buildMacroSeeds input.macroFlag input.source input.target (fun x => x) input.weight).val v ↔ _
    exact buildStoredMacroSeeds_correct input (fun x => x) v lo
  change lo ≤ (buildIndexedSeeds partition.stateBlock (fun i => match data.index.symm i with
    | .ord y => physical (P.statePhys y)
    | .treeIn _ => ⊤
    | .treeOut _ => ⊤)).val B ↔ _
  rw [buildIndexedSeeds_correct]
  constructor
  · intro h e y hm hB
    have hy := h (data.index (.ord y)) hB
    simp only [Equiv.symm_apply_apply] at hy
    exact (hs _ _).mp hy e hm.1 hm.2
  · intro h i hi
    cases hz : data.index.symm i with
    | treeIn _ => exact le_top
    | treeOut _ => exact le_top
    | ord y =>
      apply (hs _ _).mpr
      intro e he hb
      exact h e y ⟨he, hb⟩ (by
        have hh := congrArg data.index hz
        simp only [Equiv.apply_symm_apply] at hh
        rw [← hh]; exact hi)

noncomputable def buildStoredOuterOutgoingValues : Comp (Fin partition.size → WithTop ℝ) :=
  let seed := buildStoredOuterOutgoingSeeds partition input
  let graph := buildStoredAugmentedReverseQuotientGraph network partition
  let values := propagateDAGMin graph.val (storedAugmentedReverseQuotientGraph_isDAG network partition) seed.val
  {val := values.val, trace := graph.trace ++ seed.trace ++ values.trace}

theorem buildStoredOuterOutgoingValues_correct (z : AugState D cert hmst) :
    (buildStoredOuterOutgoingValues network partition input).val (partition.stateBlock (data.index z)) =
      augO_0 D cert hmst z := by
  let seed := (buildStoredOuterOutgoingSeeds partition input).val
  let Q := storedAugmentedReverseQuotientGraph network partition
  let out := (propagateDAGMin Q (storedAugmentedReverseQuotientGraph_isDAG network partition) seed).val
  change out (partition.stateBlock (data.index z)) = _
  have hp := propagateDAGMin_correct Q (storedAugmentedReverseQuotientGraph_isDAG network partition) seed
  have hs := buildStoredOuterOutgoingSeeds_correct partition input
  apply le_antisymm
  · cases ho : augO_0 D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e, y, q, hm, hmf, hwd⟩ := augO_0_attained D cert hmst ho
      have hr := (storedAugmentedReverseQuotientGraph_augReachable network partition _ _).mpr ⟨q, hmf⟩
      have hout : out (partition.stateBlock (data.index z)) ≤ seed (partition.stateBlock (data.index (.ord y))) :=
        (hp _ _).mp (le_refl _) _ hr
      have hw := (hs _ _).mp hout e y hm rfl
      rw [hwd] at hw
      exact hw
  · apply (hp _ _).mpr
    intro B hB
    apply (hs B _).mpr
    intro e y hm hyB
    apply augO_0_le_of_pair D cert hmst hm
    apply (storedAugmentedReverseQuotientGraph_augReachable network partition _ _).mp
    change Q.Reachable (partition.stateBlock (data.index (.ord y))) (partition.stateBlock (data.index z))
    rw [hyB]; exact hB

noncomputable def buildStoredOuterBaseValues : Comp (OuterBaseValues D cert hmst) :=
  Comp.bind (buildStoredAugmentedBlockPartition network) fun partition =>
  let incoming := buildStoredOuterIncomingValues network partition input
  let outgoing := buildStoredOuterOutgoingValues network partition input
  let maxima := buildCertifiedMaxTable
    (fun i : Fin data.size => incoming.val (partition.stateBlock i))
    (fun i => outgoing.val (partition.stateBlock i))
  {val := {
    incoming := fun z => incoming.val (partition.stateBlock (data.index z))
    outgoing := fun z => outgoing.val (partition.stateBlock (data.index z))
    base := fun z => maxima.val.val (data.index z)
    incoming_eq := funext (buildStoredOuterIncomingValues_correct network partition input)
    outgoing_eq := funext (buildStoredOuterOutgoingValues_correct network partition input)
    base_eq := by
      funext z
      exact (maxima.val.property (data.index z)).trans (congrArg₂ max
        (buildStoredOuterIncomingValues_correct network partition input z)
        (buildStoredOuterOutgoingValues_correct network partition input z)) }
   trace := incoming.trace ++ outgoing.trace ++ maxima.trace}

end SSSP.Outer
