import SSSP.Outer.OuterBottleneckConstruction
import SSSP.Outer.WitnessedDAGMin
import SSSP.Outer.WitnessedMacroSeeds
import SSSP.Outer.WitnessedIndexedSeeds

/-! Witnessed `I_0` and `O_0` sweeps (Section 8.2): the same quotient-DAG minimum
propagations as `buildOuterBaseValues`, but every finite register also stores the
pointer of an attaining macro edge. "A finite `B_0` stores the pointer of an attaining
macro" is exactly what the macro-name compression of Lemma 8.4 consumes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Witnessed forward sweep: macro seeds at native-entry blocks, then propagation. -/
noncomputable def buildOuterIncomingWitnesses :
    Comp (Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m)) :=
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun h => augBlockOf D cert hmst (.ord (P.inNativeState h))
  Comp.bind (certifiedForwardQuotient D cert hmst) fun graph =>
    Comp.bind (buildWitnessMacroSeeds P.isMacro PG.u PG.v block PG.w) fun seed =>
      Eq.mp (congrArg (fun Q : Digraph => Comp (Fin Q.k → WitnessedMinimum (Fin PG.m))) graph.property)
        (propagateWitnessDAGMin graph.val
          (Eq.mpr (congrArg Digraph.IsDAG graph.property) (builtOuterQuotient_isDAG D cert hmst))
          (Eq.mpr (congrArg (fun Q : Digraph => Fin Q.k → WitnessedMinimum (Fin PG.m)) graph.property)
            seed))

set_option maxHeartbeats 1600000 in
theorem buildOuterIncomingWitnesses_value (z : AugState D cert hmst) :
    WitnessedMinimum.value ((buildOuterIncomingWitnesses D cert hmst).val (augBlockOf D cert hmst z)) =
      augI_0 D cert hmst z := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun h => augBlockOf D cert hmst (.ord (P.inNativeState h))
  let seed := (buildWitnessMacroSeeds P.isMacro PG.u PG.v block PG.w).val
  let Q := builtOuterQuotient D cert hmst
  have hv := congrFun (propagateWitnessDAGMin_value Q (builtOuterQuotient_isDAG D cert hmst) seed)
    (augBlockOf D cert hmst z)
  have hs : witnessTableValue seed = (buildMacroSeeds P.isMacro PG.u PG.v block PG.w).val :=
    buildWitnessMacroSeeds_value P.isMacro PG.u PG.v block PG.w
  rw [hs] at hv
  change witnessTableValue (propagateWitnessDAGMin Q (builtOuterQuotient_isDAG D cert hmst) seed).val
    (augBlockOf D cert hmst z) = _
  rw [hv]
  exact buildOuterIncomingValues_correct D cert hmst z

theorem buildOuterIncomingWitnesses_origin (B : Fin (augNumBlocks D cert hmst)) (w : ℝ)
    (e : Fin (outerPrunedGraph D cert hmst).m)
    (h : (buildOuterIncomingWitnesses D cert hmst).val B = some (w, e)) :
    (outerRadialParams D cert hmst).isMacro e = true ∧ (outerPrunedGraph D cert hmst).w e = w := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun h => augBlockOf D cert hmst (.ord (P.inNativeState h))
  let seed := (buildWitnessMacroSeeds P.isMacro PG.u PG.v block PG.w).val
  let Q := builtOuterQuotient D cert hmst
  have ho := propagateWitnessDAGMin_origin Q (builtOuterQuotient_isDAG D cert hmst) seed B w e h
  obtain ⟨s, hs, _⟩ := ho
  have hh := buildWitnessMacroSeeds_origin P.isMacro PG.u PG.v block PG.w s w e hs
  exact ⟨hh.1, hh.2.1⟩

theorem buildOuterIncomingWitnesses_cost :
    (buildOuterIncomingWitnesses D cert hmst).cost ≤ 400 * (G.m + G.n) := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun h => augBlockOf D cert hmst (.ord (P.inNativeState h))
  let seeds := buildWitnessMacroSeeds P.isMacro PG.u PG.v block PG.w
  let Q := builtOuterQuotient D cert hmst
  have hc0 : (buildOuterIncomingWitnesses D cert hmst).cost =
      (buildOuterQuotient D cert hmst false).cost +
        (seeds.cost + (propagateWitnessDAGMin Q (builtOuterQuotient_isDAG D cert hmst) seeds.val).cost) := by
    simp only [buildOuterIncomingWitnesses, Comp.bind_cost']
    rfl
  have hs : seeds.cost ≤ Q.k + 49 * PG.m+1 := buildWitnessMacroSeeds_cost P.isMacro PG.u PG.v block PG.w
  have hp := propagateWitnessDAGMin_cost Q (builtOuterQuotient_isDAG D cert hmst) seeds.val
  have hg := buildOuterQuotient_cost D cert hmst false
  have hk : Q.k ≤ 6 * G.n := augNumBlocks_le D cert hmst
  have hl : Q.l ≤ (outerArcList D cert hmst).length := builtOuterQuotient_l_le D cert hmst
  have hm : PG.m ≤ G.m := outerPrunedGraph_m_le D cert hmst
  have harcs := outerArcList_length_le D cert hmst
  have hn : 1 ≤ G.n := G.n_pos
  change (buildOuterQuotient D cert hmst false).cost ≤ Q.k + 9 * (outerArcList D cert hmst).length at hg
  omega

/-- Witnessed outgoing seeds: physical macro endpoint minima copied to every ordinary state. -/
noncomputable def buildOuterOutgoingWitnessSeeds :
    Comp (Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m)) :=
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  Comp.bind (buildWitnessMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w) fun physical =>
    buildWitnessIndexedSeeds (fun i => augBlockOf D cert hmst (eqv.symm i))
      (fun i => match eqv.symm i with
        | .ord y => physical (P.statePhys y)
        | .treeIn _ => none
        | .treeOut _ => none)

theorem buildOuterOutgoingWitnessSeeds_value :
    witnessTableValue (buildOuterOutgoingWitnessSeeds D cert hmst).val =
      (buildOuterOutgoingSeeds D cert hmst).val := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  let physical := (buildWitnessMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w).val
  have hphys : witnessTableValue physical = (buildMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w).val :=
    buildWitnessMacroSeeds_value P.isMacro PG.u PG.v (fun x => x) PG.w
  have h := buildWitnessIndexedSeeds_value (fun i => augBlockOf D cert hmst (eqv.symm i))
    (fun i => match eqv.symm i with
      | .ord y => physical (P.statePhys y)
      | .treeIn _ => none
      | .treeOut _ => none)
  change witnessTableValue (buildWitnessIndexedSeeds (fun i => augBlockOf D cert hmst (eqv.symm i))
    (fun i => match eqv.symm i with
      | .ord y => physical (P.statePhys y)
      | .treeIn _ => none
      | .treeOut _ => none)).val = _
  rw [h]
  change _ = (buildIndexedSeeds (fun i => augBlockOf D cert hmst (eqv.symm i))
    (fun i => match eqv.symm i with
      | .ord y => (buildMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w).val (P.statePhys y)
      | .treeIn _ => ⊤
      | .treeOut _ => ⊤)).val
  congr 2
  funext i
  simp only [witnessTableValue]
  cases eqv.symm i with
  | ord y => exact congrFun hphys (P.statePhys y)
  | treeIn _ => rfl
  | treeOut _ => rfl

theorem buildOuterOutgoingWitnessSeeds_origin (B : Fin (augNumBlocks D cert hmst)) (w : ℝ)
    (e : Fin (outerPrunedGraph D cert hmst).m)
    (h : (buildOuterOutgoingWitnessSeeds D cert hmst).val B = some (w, e)) :
    (outerRadialParams D cert hmst).isMacro e = true ∧ (outerPrunedGraph D cert hmst).w e = w := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  let physical := (buildWitnessMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w).val
  obtain ⟨v, _, hv⟩ := buildWitnessIndexedSeeds_origin (fun i => augBlockOf D cert hmst (eqv.symm i))
    (fun i => match eqv.symm i with
      | .ord y => physical (P.statePhys y)
      | .treeIn _ => none
      | .treeOut _ => none) B w e h
  revert hv
  cases eqv.symm v with
  | ord y =>
    intro hv
    have hh := buildWitnessMacroSeeds_origin P.isMacro PG.u PG.v (fun x => x) PG.w _ w e hv
    exact ⟨hh.1, hh.2.1⟩
  | treeIn _ => intro hv; cases hv
  | treeOut _ => intro hv; cases hv

theorem buildOuterOutgoingWitnessSeeds_cost :
    (buildOuterOutgoingWitnessSeeds D cert hmst).cost ≤
      G.n + 49 * (outerPrunedGraph D cert hmst).m + augNumBlocks D cert hmst +
        26 * Fintype.card (AugState D cert hmst)+2 := by
  unfold buildOuterOutgoingWitnessSeeds
  simp only [Comp.bind_cost']
  have hp := buildWitnessMacroSeeds_cost (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
    (fun x => x) (outerPrunedGraph D cert hmst).w
  have hi := buildWitnessIndexedSeeds_cost
    (fun i => augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i))
    (fun i => match (outerStateEquiv D cert hmst).symm i with
      | .ord y => (buildWitnessMacroSeeds (outerRadialParams D cert hmst).isMacro
          (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
          (fun x => x) (outerPrunedGraph D cert hmst).w).val
            ((outerRadialParams D cert hmst).statePhys y)
      | .treeIn _ => none
      | .treeOut _ => none)
  change (buildWitnessMacroSeeds (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
    (fun x => x) (outerPrunedGraph D cert hmst).w).cost ≤
      G.n + 49 * (outerPrunedGraph D cert hmst).m+1 at hp
  omega

/-- Witnessed reverse sweep for `O_0`. -/
noncomputable def buildOuterOutgoingWitnesses :
    Comp (Fin (augNumBlocks D cert hmst) →
      WitnessedMinimum (Fin (outerPrunedGraph D cert hmst).m)) :=
  let PG := outerPrunedGraph D cert hmst
  Comp.bind (certifiedReverseQuotient D cert hmst) fun graph =>
    Comp.bind (buildOuterOutgoingWitnessSeeds D cert hmst) fun seed =>
      Eq.mp (congrArg (fun Q : Digraph => Comp (Fin Q.k → WitnessedMinimum (Fin PG.m))) graph.property)
        (propagateWitnessDAGMin graph.val
          (Eq.mpr (congrArg Digraph.IsDAG graph.property) (builtOuterReverseQuotient_isDAG D cert hmst))
          (Eq.mpr (congrArg (fun Q : Digraph => Fin Q.k → WitnessedMinimum (Fin PG.m)) graph.property)
            seed))

set_option maxHeartbeats 1600000 in
theorem buildOuterOutgoingWitnesses_value (z : AugState D cert hmst) :
    WitnessedMinimum.value ((buildOuterOutgoingWitnesses D cert hmst).val (augBlockOf D cert hmst z)) =
      augO_0 D cert hmst z := by
  let seed := (buildOuterOutgoingWitnessSeeds D cert hmst).val
  let Q := builtOuterReverseQuotient D cert hmst
  have hv := congrFun (propagateWitnessDAGMin_value Q (builtOuterReverseQuotient_isDAG D cert hmst) seed)
    (augBlockOf D cert hmst z)
  rw [buildOuterOutgoingWitnessSeeds_value] at hv
  change witnessTableValue (propagateWitnessDAGMin Q (builtOuterReverseQuotient_isDAG D cert hmst) seed).val
    (augBlockOf D cert hmst z) = _
  rw [hv]
  exact buildOuterOutgoingValues_correct D cert hmst z

theorem buildOuterOutgoingWitnesses_origin (B : Fin (augNumBlocks D cert hmst)) (w : ℝ)
    (e : Fin (outerPrunedGraph D cert hmst).m)
    (h : (buildOuterOutgoingWitnesses D cert hmst).val B = some (w, e)) :
    (outerRadialParams D cert hmst).isMacro e = true ∧ (outerPrunedGraph D cert hmst).w e = w := by
  let seed := (buildOuterOutgoingWitnessSeeds D cert hmst).val
  let Q := builtOuterReverseQuotient D cert hmst
  obtain ⟨s, hs, _⟩ :=
    propagateWitnessDAGMin_origin Q (builtOuterReverseQuotient_isDAG D cert hmst) seed B w e h
  exact buildOuterOutgoingWitnessSeeds_origin D cert hmst s w e hs

theorem buildOuterOutgoingWitnesses_cost :
    (buildOuterOutgoingWitnesses D cert hmst).cost ≤ 600 * (G.m + G.n) := by
  let Q := builtOuterReverseQuotient D cert hmst
  let seeds := buildOuterOutgoingWitnessSeeds D cert hmst
  have hc0 : (buildOuterOutgoingWitnesses D cert hmst).cost =
      (buildOuterQuotient D cert hmst true).cost +
        (seeds.cost + (propagateWitnessDAGMin Q (builtOuterReverseQuotient_isDAG D cert hmst) seeds.val).cost) := by
    simp only [buildOuterOutgoingWitnesses, Comp.bind_cost']
    rfl
  have hs := buildOuterOutgoingWitnessSeeds_cost D cert hmst
  have hp := propagateWitnessDAGMin_cost Q (builtOuterReverseQuotient_isDAG D cert hmst) seeds.val
  have hg := buildOuterQuotient_cost D cert hmst true
  have hk : Q.k ≤ 6 * G.n := augNumBlocks_le D cert hmst
  have hl : Q.l ≤ (outerArcList D cert hmst).length := builtOuterReverseQuotient_l_le D cert hmst
  have hm := outerPrunedGraph_m_le D cert hmst
  have hstates := card_augState_le D cert hmst
  have harcs := outerArcList_length_le D cert hmst
  have hn : 1 ≤ G.n := G.n_pos
  change seeds.cost ≤ G.n + 49 * (outerPrunedGraph D cert hmst).m + Q.k +
    26 * Fintype.card (AugState D cert hmst)+2 at hs
  change (buildOuterQuotient D cert hmst true).cost ≤ Q.k + 9 * (outerArcList D cert hmst).length at hg
  omega

/-- Select the attaining macro pointer of `B_0 = max(I_0, O_0)` from the two returned
witnessed registers (one comparison). Infinite whenever either register is infinite. -/
noncomputable def selectBaseWitness {α : Type} (incoming outgoing : WitnessedMinimum α) :
    Comp (WitnessedMinimum α) :=
  Comp.bind (Comp.emit .branch incoming) fun incoming =>
  Comp.bind (Comp.emit .branch outgoing) fun outgoing =>
    match incoming, outgoing with
    | some a, some c =>
      Comp.bind (Comp.realLe c.1 a.1) fun pick =>
      Comp.bind (Comp.emit .branch pick) fun pick =>
        if pick then Comp.emit .arrayRead (some a) else Comp.emit .arrayRead (some c)
    | _, _ => Comp.emit .arrayRead none

theorem selectBaseWitness_cost {α : Type} (incoming outgoing : WitnessedMinimum α) :
    (selectBaseWitness incoming outgoing).cost ≤ 5 := by
  unfold selectBaseWitness
  rcases incoming with _ | a <;> rcases outgoing with _ | c <;>
    simp [Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.realLe_cost] <;> split_ifs <;> simp

theorem selectBaseWitness_value {α : Type} (incoming outgoing : WitnessedMinimum α) :
    WitnessedMinimum.value (selectBaseWitness incoming outgoing).val =
      max (WitnessedMinimum.value incoming) (WitnessedMinimum.value outgoing) := by
  unfold selectBaseWitness
  rcases incoming with _ | a <;> rcases outgoing with _ | c <;>
    simp only [Comp.bind_val', Comp.emit_val, WitnessedMinimum.value, le_top, max_eq_left, max_eq_right]
  · simp only [Comp.realLe, Comp.emit_val]
    by_cases h : c.1 ≤ a.1
    · simp only [h, decide_true, ↓reduceIte, Comp.emit_val]
      exact (max_eq_left (by exact_mod_cast h)).symm
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.emit_val]
      exact (max_eq_right (by exact_mod_cast (le_of_lt (lt_of_not_ge h)))).symm

theorem selectBaseWitness_origin {α : Type} (incoming outgoing : WitnessedMinimum α) (w : ℝ) (x : α)
    (h : (selectBaseWitness incoming outgoing).val = some (w, x)) :
    incoming = some (w, x) ∨ outgoing = some (w, x) := by
  unfold selectBaseWitness at h
  rcases incoming with _ | a <;> rcases outgoing with _ | c <;>
    simp only [Comp.bind_val', Comp.emit_val, reduceCtorEq] at h
  simp only [Comp.realLe, Comp.emit_val] at h
  split_ifs at h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

end SSSP.Outer
