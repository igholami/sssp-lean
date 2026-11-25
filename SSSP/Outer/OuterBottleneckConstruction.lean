import SSSP.Outer.BottleneckDefinitions
import SSSP.Outer.DAGPropagation
import SSSP.Outer.BottleneckPropagation
import SSSP.Outer.QuotientConstruction
import SSSP.Outer.CertifiedQuotient
import SSSP.Outer.MacroSeedConstruction
import SSSP.Outer.IndexedSeedConstruction

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-- Concatenation preserves macro-free reachability. -/
theorem augMacroFreeReachable_trans {x y z : AugState D cert hmst}
    (hxy : AugMacroFreeReachable D cert hmst x y)
    (hyz : AugMacroFreeReachable D cert hmst y z) :
    AugMacroFreeReachable D cert hmst x z := by
  obtain ⟨p, hp⟩ := hxy
  obtain ⟨q, hq⟩ := hyz
  exact ⟨p.append q, (p.isMacroFree_append q).mpr ⟨hp, hq⟩⟩

/-- Collapsing an intrastate block preserves reachability in both directions. -/
theorem augInSameBlock_macroFreeReachable {x y : AugState D cert hmst}
    (h : AugInSameBlock D cert hmst x y) :
    AugMacroFreeReachable D cert hmst x y := by
  induction h with
  | refl => exact ⟨.nil _, trivial⟩
  | tail _ hstep ih =>
    obtain ⟨ox, oy, i, rfl, rfl, harc⟩ := hstep
    apply augMacroFreeReachable_trans D cert hmst ih
    exact ⟨.cons (.ord (.intrastate i)) ⟨ox, oy, rfl, rfl, harc⟩ (.nil _), ⟨rfl, trivial⟩⟩

/-- A macro-free state walk projects to a walk of its actual block quotient. -/
theorem augMacroFreeReachable_quotient {x y : AugState D cert hmst}
    (h : AugMacroFreeReachable D cert hmst x y) :
    (augBlockQuotientDigraph D cert hmst).Reachable
      (augBlockOf D cert hmst x) (augBlockOf D cert hmst y) := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact ⟨.nil _⟩
  | @cons x y z k harc rest ih =>
    obtain ⟨q⟩ := ih hp.2
    by_cases heq : augBlockOf D cert hmst x = augBlockOf D cert hmst y
    · rw [heq]; exact ⟨q⟩
    · exact ⟨.cons ((mem_augBlockQuotient_adj_iff D cert hmst _ _).mpr
        ⟨heq, x, y, k, rfl, rfl, harc, hp.1⟩) q⟩

private theorem quotient_walk_lift {B C : Fin (augBlockQuotientDigraph D cert hmst).k}
    (p : (augBlockQuotientDigraph D cert hmst).Walk B C) :
    ∀ (x y : AugState D cert hmst), augBlockOf D cert hmst x = B →
      augBlockOf D cert hmst y = C → AugMacroFreeReachable D cert hmst x y := by
  induction p with
  | nil B =>
    intro x y hx hy
    exact augInSameBlock_macroFreeReachable D cert hmst
      ((augBlockOf_eq_iff D cert hmst x y).mp (hx.trans hy.symm))
  | @cons B C E hBC rest ih =>
    intro x y hx hy
    obtain ⟨_, a, c, k, ha, hc, harc, hnm⟩ :=
      (mem_augBlockQuotient_adj_iff D cert hmst B C).mp hBC
    have hxa := augInSameBlock_macroFreeReachable D cert hmst
      ((augBlockOf_eq_iff D cert hmst x a).mp (hx.trans ha.symm))
    have hcy := ih c y hc hy
    apply augMacroFreeReachable_trans D cert hmst hxa
    obtain ⟨q, hq⟩ := hcy
    exact ⟨.cons k harc q, ⟨hnm, hq⟩⟩

/-- The finite DAG used by the traced sweep has exactly the macro-free
reachability relation of the augmented state graph. -/
theorem augBlockQuotient_reachable_iff (x y : AugState D cert hmst) :
    (augBlockQuotientDigraph D cert hmst).Reachable
      (augBlockOf D cert hmst x) (augBlockOf D cert hmst y) ↔
    AugMacroFreeReachable D cert hmst x y := by
  constructor
  · rintro ⟨p⟩
    exact quotient_walk_lift D cert hmst p x y rfl rfl
  · exact augMacroFreeReachable_quotient D cert hmst

/-- Traced endpoint initialization followed by the actual forward quotient-DAG sweep. -/
noncomputable def buildOuterIncomingValues :
    Comp (Fin (augNumBlocks D cert hmst) → WithTop ℝ) :=
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun h => augBlockOf D cert hmst (.ord (P.inNativeState h))
  Comp.bind (certifiedForwardQuotient D cert hmst) fun graph =>
    Comp.bind (buildMacroSeeds P.isMacro PG.u PG.v block PG.w) fun seed =>
      Eq.mp (congrArg (fun Q : Digraph => Comp (Fin Q.k → WithTop ℝ)) graph.property)
        (propagateDAGMin graph.val
          (Eq.mpr (congrArg Digraph.IsDAG graph.property) (builtOuterQuotient_isDAG D cert hmst))
          (Eq.mpr (congrArg (fun Q : Digraph => Fin Q.k → WithTop ℝ) graph.property) seed))

/-- Forward propagation computes exactly the paper's incoming macro value. -/
theorem buildOuterIncomingValues_correct (z : AugState D cert hmst) :
    (buildOuterIncomingValues D cert hmst).val (augBlockOf D cert hmst z) =
      augI_0 D cert hmst z := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun h => augBlockOf D cert hmst (.ord (P.inNativeState h))
  let seed := (buildMacroSeeds P.isMacro PG.u PG.v block PG.w).val
  let Q := builtOuterQuotient D cert hmst
  let out := (propagateDAGMin Q (builtOuterQuotient_isDAG D cert hmst) seed).val
  change out (augBlockOf D cert hmst z) = augI_0 D cert hmst z
  have hp := propagateDAGMin_correct Q (builtOuterQuotient_isDAG D cert hmst) seed
  have hs := buildMacroSeeds_correct P.isMacro PG.u PG.v block PG.w
  apply le_antisymm
  · cases hi : augI_0 D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e, h, q, hm, hmf, hwd⟩ := augI_0_attained D cert hmst hi
      have hreach := (builtOuterQuotient_reachable_iff D cert hmst _ _).mpr
        (augMacroFreeReachable_quotient D cert hmst ⟨q, hmf⟩)
      have hout : out (augBlockOf D cert hmst z) ≤ seed (block h) :=
        (hp _ _).mp (le_refl _) (block h) hreach
      have hseed := (hs (block h) (out (augBlockOf D cert hmst z))).mp hout e hm.1
        (by
          rcases hm.2 with hh | hh
          · exact Or.inl (congrArg block hh)
          · exact Or.inr (congrArg block hh))
      rw [hwd] at hseed
      exact hseed
  · apply (hp _ _).mpr
    intro B hB
    apply (hs B _).mpr
    intro e he hends
    rcases hends with hbu | hbv
    · apply augI_0_le_of_pair D cert hmst ⟨he, Or.inl rfl⟩
      apply (augBlockQuotient_reachable_iff D cert hmst _ _).mp
      apply (builtOuterQuotient_reachable_iff D cert hmst _ _).mp
      change Q.Reachable (block (PG.u e)) (augBlockOf D cert hmst z)
      rw [hbu]
      exact hB
    · apply augI_0_le_of_pair D cert hmst ⟨he, Or.inr rfl⟩
      apply (augBlockQuotient_reachable_iff D cert hmst _ _).mp
      apply (builtOuterQuotient_reachable_iff D cert hmst _ _).mp
      change Q.Reachable (block (PG.v e)) (augBlockOf D cert hmst z)
      rw [hbv]
      exact hB

theorem buildOuterIncomingValues_cost :
    (buildOuterIncomingValues D cert hmst).cost ≤ 400 * (G.m + G.n) := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let block := fun h => augBlockOf D cert hmst (.ord (P.inNativeState h))
  let seeds := buildMacroSeeds P.isMacro PG.u PG.v block PG.w
  let Q := builtOuterQuotient D cert hmst
  have hc0 : (buildOuterIncomingValues D cert hmst).cost =
      (buildOuterQuotient D cert hmst false).cost +
        (Comp.bind seeds fun seed => propagateDAGMin Q (builtOuterQuotient_isDAG D cert hmst) seed).cost :=
    Comp.bind_cost' _ _
  have hc1 := Comp.bind_cost' seeds
    (fun seed => propagateDAGMin Q (builtOuterQuotient_isDAG D cert hmst) seed)
  have hs : seeds.cost ≤ Q.k + 18 * PG.m := buildMacroSeeds_cost P.isMacro PG.u PG.v block PG.w
  have hp := propagateDAGMin_cost Q (builtOuterQuotient_isDAG D cert hmst) seeds.val
  have hg := buildOuterQuotient_cost D cert hmst false
  have hk : Q.k ≤ 6 * G.n := augNumBlocks_le D cert hmst
  have hl : Q.l ≤ (outerArcList D cert hmst).length := builtOuterQuotient_l_le D cert hmst
  have hm : PG.m ≤ G.m := outerPrunedGraph_m_le D cert hmst
  have harcs := outerArcList_length_le D cert hmst
  have hn : 1 ≤ G.n := G.n_pos
  change (buildOuterQuotient D cert hmst false).cost ≤ Q.k + 9 * (outerArcList D cert hmst).length at hg
  omega

/-- Initialize outgoing values by scanning macro endpoints on physical vertices,
then passing each vertex's actual computed minimum to all its state copies. -/
noncomputable def buildOuterOutgoingSeeds :
    Comp (Fin (augNumBlocks D cert hmst) → WithTop ℝ) :=
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  Comp.bind (buildMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w) fun physical =>
    buildIndexedSeeds (fun i => augBlockOf D cert hmst (eqv.symm i))
      (fun i => match eqv.symm i with
        | .ord y => physical (P.statePhys y)
        | .treeIn _ => ⊤
        | .treeOut _ => ⊤)

/-- Every outgoing seed is exactly the minimum macro edge weight over ordinary
copies in its block; no special owner-tree state is spuriously seeded. -/
theorem buildOuterOutgoingSeeds_correct (B : Fin (augNumBlocks D cert hmst))
    (lo : WithTop ℝ) :
    lo ≤ (buildOuterOutgoingSeeds D cert hmst).val B ↔
      ∀ (e : Fin (outerPrunedGraph D cert hmst).m)
        (y : StateVertex (outerRadialParams D cert hmst)),
        IsMacroEndpoint (outerRadialParams D cert hmst) e
          ((outerRadialParams D cert hmst).statePhys y) →
        augBlockOf D cert hmst (.ord y) = B → lo ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := by
  let P := outerRadialParams D cert hmst
  let PG := outerPrunedGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  let physical := (buildMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w).val
  let value : Fin (Fintype.card (AugState D cert hmst)) → WithTop ℝ := fun i =>
    match eqv.symm i with
    | .ord y => physical (P.statePhys y)
    | .treeIn _ => ⊤
    | .treeOut _ => ⊤
  change lo ≤ (buildIndexedSeeds (fun i => augBlockOf D cert hmst (eqv.symm i)) value).val B ↔ _
  rw [buildIndexedSeeds_correct]
  constructor
  · intro h e y hm hB
    have hy := h (eqv (.ord y)) (by simpa only [Equiv.symm_apply_apply] using hB)
    have hy' : lo ≤ physical (P.statePhys y) := by simpa only [value, Equiv.symm_apply_apply] using hy
    exact (buildMacroSeeds_correct P.isMacro PG.u PG.v (fun x => x) PG.w _ lo).mp hy' e hm.1 hm.2
  · intro h i hi
    change lo ≤ (match eqv.symm i with
      | .ord y => physical (P.statePhys y)
      | .treeIn _ => ⊤
      | .treeOut _ => ⊤)
    cases hz : eqv.symm i with
    | treeIn _ => exact le_top
    | treeOut _ => exact le_top
    | ord y =>
      change lo ≤ physical (P.statePhys y)
      apply (buildMacroSeeds_correct P.isMacro PG.u PG.v (fun x => x) PG.w _ lo).mpr
      intro e he hb
      exact h e y ⟨he, hb⟩ (by simpa only [hz] using hi)

 theorem buildOuterOutgoingSeeds_cost :
    (buildOuterOutgoingSeeds D cert hmst).cost ≤
      G.n + 18 * (outerPrunedGraph D cert hmst).m + augNumBlocks D cert hmst +
        8 * Fintype.card (AugState D cert hmst) := by
  unfold buildOuterOutgoingSeeds
  simp only [Comp.bind_cost']
  have hp := buildMacroSeeds_cost (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
    (fun x => x) (outerPrunedGraph D cert hmst).w
  have hi := buildIndexedSeeds_cost
    (fun i => augBlockOf D cert hmst ((outerStateEquiv D cert hmst).symm i))
    (fun i => match (outerStateEquiv D cert hmst).symm i with
      | .ord y => (buildMacroSeeds (outerRadialParams D cert hmst).isMacro
          (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
          (fun x => x) (outerPrunedGraph D cert hmst).w).val
            ((outerRadialParams D cert hmst).statePhys y)
      | .treeIn _ => ⊤
      | .treeOut _ => ⊤)
  change (buildMacroSeeds (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
    (fun x => x) (outerPrunedGraph D cert hmst).w).cost ≤
      G.n + 18 * (outerPrunedGraph D cert hmst).m at hp
  omega

/-- The actual reverse quotient graph and reverse minimum sweep compute outgoing values. -/
noncomputable def buildOuterOutgoingValues :
    Comp (Fin (augNumBlocks D cert hmst) → WithTop ℝ) :=
  Comp.bind (certifiedReverseQuotient D cert hmst) fun graph =>
    Comp.bind (buildOuterOutgoingSeeds D cert hmst) fun seed =>
      Eq.mp (congrArg (fun Q : Digraph => Comp (Fin Q.k → WithTop ℝ)) graph.property)
        (propagateDAGMin graph.val
          (Eq.mpr (congrArg Digraph.IsDAG graph.property) (builtOuterReverseQuotient_isDAG D cert hmst))
          (Eq.mpr (congrArg (fun Q : Digraph => Fin Q.k → WithTop ℝ) graph.property) seed))

 theorem buildOuterOutgoingValues_correct (z : AugState D cert hmst) :
    (buildOuterOutgoingValues D cert hmst).val (augBlockOf D cert hmst z) = augO_0 D cert hmst z := by
  let seed := (buildOuterOutgoingSeeds D cert hmst).val
  let Q := builtOuterReverseQuotient D cert hmst
  let out := (propagateDAGMin Q (builtOuterReverseQuotient_isDAG D cert hmst) seed).val
  change out (augBlockOf D cert hmst z) = augO_0 D cert hmst z
  have hp := propagateDAGMin_correct Q (builtOuterReverseQuotient_isDAG D cert hmst) seed
  have hs := buildOuterOutgoingSeeds_correct D cert hmst
  apply le_antisymm
  · cases ho : augO_0 D cert hmst z with
    | top => exact le_top
    | coe d =>
      obtain ⟨e, y, q, hm, hmf, hwd⟩ := augO_0_attained D cert hmst ho
      have hreach := (builtOuterReverseQuotient_reachable_iff D cert hmst _ _).mpr
        (augMacroFreeReachable_quotient D cert hmst ⟨q, hmf⟩)
      have hout : out (augBlockOf D cert hmst z) ≤ seed (augBlockOf D cert hmst (.ord y)) :=
        (hp _ _).mp (le_refl _) _ hreach
      have hseed := (hs _ _).mp hout e y hm rfl
      rw [hwd] at hseed
      exact hseed
  · apply (hp _ _).mpr
    intro B hB
    apply (hs B _).mpr
    intro e y hm hyB
    apply augO_0_le_of_pair D cert hmst hm
    apply (augBlockQuotient_reachable_iff D cert hmst _ _).mp
    have hh := (builtOuterReverseQuotient_reachable_iff D cert hmst B (augBlockOf D cert hmst z)).mp hB
    rw [hyB]
    exact hh

 theorem buildOuterOutgoingValues_cost :
    (buildOuterOutgoingValues D cert hmst).cost ≤ 400 * (G.m + G.n) := by
  let Q := builtOuterReverseQuotient D cert hmst
  let seeds := buildOuterOutgoingSeeds D cert hmst
  have hc0 : (buildOuterOutgoingValues D cert hmst).cost =
      (buildOuterQuotient D cert hmst true).cost +
        (Comp.bind seeds fun seed => propagateDAGMin Q (builtOuterReverseQuotient_isDAG D cert hmst) seed).cost :=
    Comp.bind_cost' _ _
  have hc1 := Comp.bind_cost' seeds
    (fun seed => propagateDAGMin Q (builtOuterReverseQuotient_isDAG D cert hmst) seed)
  have hs := buildOuterOutgoingSeeds_cost D cert hmst
  have hp := propagateDAGMin_cost Q (builtOuterReverseQuotient_isDAG D cert hmst) seeds.val
  have hg := buildOuterQuotient_cost D cert hmst true
  have hk : Q.k ≤ 6 * G.n := augNumBlocks_le D cert hmst
  have hl : Q.l ≤ (outerArcList D cert hmst).length := builtOuterReverseQuotient_l_le D cert hmst
  have hm := outerPrunedGraph_m_le D cert hmst
  have hstates := card_augState_le D cert hmst
  have harcs := outerArcList_length_le D cert hmst
  have hn : 1 ≤ G.n := G.n_pos
  change seeds.cost ≤ G.n + 18 * (outerPrunedGraph D cert hmst).m + Q.k +
    8 * Fintype.card (AugState D cert hmst) at hs
  change (buildOuterQuotient D cert hmst true).cost ≤ Q.k + 9 * (outerArcList D cert hmst).length at hg
  omega

noncomputable def buildMaxTableAux {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    List (Fin n) → Comp (Fin n → WithTop ℝ)
  | [] => Comp.emitN .arrayWrite n (fun _ => ⊤)
  | x :: xs =>
      Comp.bind (buildMaxTableAux a b0 xs) fun table =>
      Comp.bind (Comp.emit .arrayRead (a x)) fun ax =>
      Comp.bind (Comp.emit .arrayRead (b0 x)) fun bx =>
      Comp.bind (compWithTopMax ax bx) fun value =>
        Comp.emit .arrayWrite (Function.update table x value)

 theorem buildMaxTableAux_val {n : ℕ} (a b0 : Fin n → WithTop ℝ)
    (xs : List (Fin n)) (y : Fin n) :
    (buildMaxTableAux a b0 xs).val y = if y ∈ xs then max (a y) (b0 y) else ⊤ := by
  induction xs with
  | nil => simp [buildMaxTableAux, Comp.emitN_val]
  | cons x xs ih =>
    simp only [buildMaxTableAux, Comp.bind_val', Comp.emit_val, compWithTopMax_val]
    by_cases he : y = x
    · subst y; simp only [Function.update_self, List.mem_cons_self, ↓reduceIte]
    · rw [Function.update_of_ne he, ih]
      simp only [List.mem_cons, he, false_or]

 theorem buildMaxTableAux_cost {n : ℕ} (a b0 : Fin n → WithTop ℝ) (xs : List (Fin n)) :
    (buildMaxTableAux a b0 xs).cost = n + 6 * xs.length := by
  induction xs with
  | nil => simp [buildMaxTableAux]
  | cons x xs ih =>
    simp only [buildMaxTableAux, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      compWithTopMax_cost, ih, List.length_cons]
    omega

structure OuterBaseValues where
  incoming : AugState D cert hmst → WithTop ℝ
  outgoing : AugState D cert hmst → WithTop ℝ
  base : AugState D cert hmst → WithTop ℝ
  incoming_eq : incoming = augI_0 D cert hmst
  outgoing_eq : outgoing = augO_0 D cert hmst
  base_eq : base = augB_0 D cert hmst

noncomputable def certifiedOuterIncomingValues :
    Comp {f : Fin (augNumBlocks D cert hmst) → WithTop ℝ //
      ∀ z, f (augBlockOf D cert hmst z) = augI_0 D cert hmst z} :=
  ⟨⟨(buildOuterIncomingValues D cert hmst).val, buildOuterIncomingValues_correct D cert hmst⟩,
    (buildOuterIncomingValues D cert hmst).trace⟩

noncomputable def certifiedOuterOutgoingValues :
    Comp {f : Fin (augNumBlocks D cert hmst) → WithTop ℝ //
      ∀ z, f (augBlockOf D cert hmst z) = augO_0 D cert hmst z} :=
  ⟨⟨(buildOuterOutgoingValues D cert hmst).val, buildOuterOutgoingValues_correct D cert hmst⟩,
    (buildOuterOutgoingValues D cert hmst).trace⟩

noncomputable def buildCertifiedMaxTable {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    Comp {f : Fin n → WithTop ℝ // ∀ i, f i = max (a i) (b0 i)} :=
  ⟨⟨(buildMaxTableAux a b0 (List.finRange n)).val, by
    intro i; rw [buildMaxTableAux_val]; simp only [List.mem_finRange, ↓reduceIte]⟩,
    (buildMaxTableAux a b0 (List.finRange n)).trace⟩

theorem buildCertifiedMaxTable_cost {n : ℕ} (a b0 : Fin n → WithTop ℝ) :
    (buildCertifiedMaxTable a b0).cost = 7 * n := by
  change (buildMaxTableAux a b0 (List.finRange n)).cost = _
  rw [buildMaxTableAux_cost, List.length_finRange]
  omega

/-- Consume the two actual sweep tables and compute `B0` by pointwise real maxima. -/
noncomputable def buildOuterBaseValues : Comp (OuterBaseValues D cert hmst) :=
  let eqv := outerStateEquiv D cert hmst
  Comp.bind (certifiedOuterIncomingValues D cert hmst) fun incoming =>
  Comp.bind (certifiedOuterOutgoingValues D cert hmst) fun outgoing =>
  Comp.bind (buildCertifiedMaxTable
    (fun x => incoming.val (augBlockOf D cert hmst (eqv.symm x)))
    (fun x => outgoing.val (augBlockOf D cert hmst (eqv.symm x)))) fun maxima =>
  Comp.pure {
    incoming := fun z => incoming.val (augBlockOf D cert hmst z)
    outgoing := fun z => outgoing.val (augBlockOf D cert hmst z)
    base := fun z => maxima.val (eqv z)
    incoming_eq := funext incoming.property
    outgoing_eq := funext outgoing.property
    base_eq := by
      funext z
      exact (maxima.property _).trans (congrArg₂ max
        (by simpa only [Equiv.symm_apply_apply] using incoming.property z)
        (by simpa only [Equiv.symm_apply_apply] using outgoing.property z)) }

 theorem buildOuterBaseValues_cost :
    (buildOuterBaseValues D cert hmst).cost ≤ 842 * (G.m + G.n) := by
  have hi := buildOuterIncomingValues_cost D cert hmst
  have ho := buildOuterOutgoingValues_cost D cert hmst
  have hs := card_augState_le D cert hmst
  simp only [buildOuterBaseValues, Comp.bind_cost', Comp.pure_cost, add_zero,
    buildCertifiedMaxTable_cost]
  change (buildOuterIncomingValues D cert hmst).cost +
    ((buildOuterOutgoingValues D cert hmst).cost + 7 * Fintype.card (AugState D cert hmst)) ≤ _
  omega

end SSSP.Outer
