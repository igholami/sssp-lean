import SSSP.Outer.BottleneckDefinitions
import SSSP.Outer.MacroSeedConstruction
import SSSP.Outer.IndexedSeedConstruction

/-! Actual state-level macro seeds for the two bottleneck sweeps. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical


variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def starEntry (h : Fin (outerPrunedGraph D cert hmst).n) :
    Fin (Fintype.card (AugState D cert hmst)) :=
  outerStateEquiv D cert hmst (.ord ((outerRadialParams D cert hmst).inNativeState h))

noncomputable def buildIncomingStarSeeds : Comp (Fin (Fintype.card (AugState D cert hmst)) → WithTop ℝ) :=
  let PG := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  buildMacroSeeds P.isMacro PG.u PG.v (starEntry D cert hmst) PG.w

noncomputable def buildPhysicalStarMin : Comp (Fin (outerPrunedGraph D cert hmst).n → WithTop ℝ) :=
  let PG := outerPrunedGraph D cert hmst
  let P := outerRadialParams D cert hmst
  buildMacroSeeds P.isMacro PG.u PG.v (fun x => x) PG.w

noncomputable def outgoingStarValues
    (physical : Fin (outerPrunedGraph D cert hmst).n → WithTop ℝ)
    (i : Fin (Fintype.card (AugState D cert hmst))) : WithTop ℝ :=
  match (outerStateEquiv D cert hmst).symm i with
  | .ord y => physical ((outerRadialParams D cert hmst).statePhys y)
  | _ => ⊤

noncomputable def buildOutgoingStarSeeds : Comp (Fin (Fintype.card (AugState D cert hmst)) → WithTop ℝ) :=
  Comp.bind (buildPhysicalStarMin D cert hmst) fun physical =>
    buildIndexedSeeds (fun x => x) (outgoingStarValues D cert hmst physical)

@[simp] theorem outgoingStarSeeds_val :
    (buildOutgoingStarSeeds D cert hmst).val = outgoingStarValues D cert hmst (buildPhysicalStarMin D cert hmst).val := by
  simp only [buildOutgoingStarSeeds, Comp.bind_val', buildIndexedSeeds_id_val]

theorem incomingStarSeeds_nonneg : ∀ i, (0 : WithTop ℝ) ≤ (buildIncomingStarSeeds D cert hmst).val i := by
  intro i
  apply (buildMacroSeeds_correct (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
    (starEntry D cert hmst) (outerPrunedGraph D cert hmst).w i 0).mpr
  intro e _ _
  exact WithTop.coe_le_coe.mpr ((outerPrunedGraph D cert hmst).w_nonneg e)

theorem physicalStarMin_nonneg : ∀ h, (0 : WithTop ℝ) ≤ (buildPhysicalStarMin D cert hmst).val h := by
  intro h
  apply (buildMacroSeeds_correct (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v
    (fun x => x) (outerPrunedGraph D cert hmst).w h 0).mpr
  intro e _ _
  exact WithTop.coe_le_coe.mpr ((outerPrunedGraph D cert hmst).w_nonneg e)

theorem outgoingStarSeeds_nonneg : ∀ i, (0 : WithTop ℝ) ≤ (buildOutgoingStarSeeds D cert hmst).val i := by
  intro i
  rw [outgoingStarSeeds_val]
  unfold outgoingStarValues
  cases (outerStateEquiv D cert hmst).symm i with
  | ord y => exact physicalStarMin_nonneg D cert hmst _
  | _ => exact le_top

theorem incomingStarSeeds_offer (e : Fin (outerPrunedGraph D cert hmst).m)
    (h : Fin (outerPrunedGraph D cert hmst).n)
    (he : IsMacroEndpoint (outerRadialParams D cert hmst) e h) :
    (buildIncomingStarSeeds D cert hmst).val (starEntry D cert hmst h) ≤
      ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := by
  apply (buildMacroSeeds_correct (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (starEntry D cert hmst)
    (outerPrunedGraph D cert hmst).w _ _).mp (le_refl _) e he.1
  exact he.2.imp (congrArg (starEntry D cert hmst)) (congrArg (starEntry D cert hmst))

theorem outgoingStarSeeds_offer (e : Fin (outerPrunedGraph D cert hmst).m)
    (y : StateVertex (outerRadialParams D cert hmst))
    (he : IsMacroEndpoint (outerRadialParams D cert hmst) e ((outerRadialParams D cert hmst).statePhys y)) :
    (buildOutgoingStarSeeds D cert hmst).val (outerStateEquiv D cert hmst (.ord y)) ≤
      ((outerPrunedGraph D cert hmst).w e : WithTop ℝ) := by
  rw [outgoingStarSeeds_val]
  simp only [outgoingStarValues, Equiv.symm_apply_apply]
  exact (buildMacroSeeds_correct (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (fun x => x)
    (outerPrunedGraph D cert hmst).w _ _).mp (le_refl _) e he.1 he.2

theorem incomingStarSeeds_lower (i : Fin (Fintype.card (AugState D cert hmst))) (lo : WithTop ℝ)
    (hlo : ∀ e h, IsMacroEndpoint (outerRadialParams D cert hmst) e h →
      starEntry D cert hmst h = i → lo ≤ ((outerPrunedGraph D cert hmst).w e : WithTop ℝ)) :
    lo ≤ (buildIncomingStarSeeds D cert hmst).val i := by
  apply (buildMacroSeeds_correct (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (starEntry D cert hmst)
    (outerPrunedGraph D cert hmst).w i lo).mpr
  intro e he hb
  rcases hb with hu | hv
  · exact hlo e _ ⟨he,Or.inl rfl⟩ hu
  · exact hlo e _ ⟨he,Or.inr rfl⟩ hv

theorem incomingStarSeeds_attained (i : Fin (Fintype.card (AugState D cert hmst))) (d : ℝ)
    (hd : (buildIncomingStarSeeds D cert hmst).val i = (d : WithTop ℝ)) :
    ∃ (e : Fin (outerPrunedGraph D cert hmst).m) (h : Fin (outerPrunedGraph D cert hmst).n),
      IsMacroEndpoint (outerRadialParams D cert hmst) e h ∧
      i = starEntry D cert hmst h ∧ (outerPrunedGraph D cert hmst).w e = d := by
  obtain ⟨e,he,hw,hentry⟩ := buildMacroSeeds_attained (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (starEntry D cert hmst)
    (outerPrunedGraph D cert hmst).w i d hd
  rcases hentry with hu | hv
  · exact ⟨e,(outerPrunedGraph D cert hmst).u e,⟨he,Or.inl rfl⟩,hu.symm,hw⟩
  · exact ⟨e,(outerPrunedGraph D cert hmst).v e,⟨he,Or.inr rfl⟩,hv.symm,hw⟩

theorem outgoingStarSeeds_attained (i : Fin (Fintype.card (AugState D cert hmst))) (d : ℝ)
    (hd : (buildOutgoingStarSeeds D cert hmst).val i = (d : WithTop ℝ)) :
    ∃ (y : StateVertex (outerRadialParams D cert hmst)) (e : Fin (outerPrunedGraph D cert hmst).m),
      i = outerStateEquiv D cert hmst (.ord y) ∧
      IsMacroEndpoint (outerRadialParams D cert hmst) e ((outerRadialParams D cert hmst).statePhys y) ∧
      (outerPrunedGraph D cert hmst).w e = d := by
  rw [outgoingStarSeeds_val] at hd
  unfold outgoingStarValues at hd
  cases hy : (outerStateEquiv D cert hmst).symm i with
  | ord y =>
    rw [hy] at hd
    obtain ⟨e,he,hw,hend⟩ := buildMacroSeeds_attained (outerRadialParams D cert hmst).isMacro
      (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (fun x => x)
      (outerPrunedGraph D cert hmst).w _ d hd
    refine ⟨y,e,?_,⟨he,hend⟩,hw⟩
    simpa only [Equiv.apply_symm_apply] using congrArg (outerStateEquiv D cert hmst) hy
  | _ => simp [hy] at hd

theorem buildIncomingStarSeeds_cost : (buildIncomingStarSeeds D cert hmst).cost ≤ 100 * (G.m + G.n) := by
  have h := buildMacroSeeds_cost (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (starEntry D cert hmst)
    (outerPrunedGraph D cert hmst).w
  have hm := outerPrunedGraph_m_le D cert hmst
  have hn := card_augState_le D cert hmst
  change (buildIncomingStarSeeds D cert hmst).cost ≤ _ at h
  have positive:=G.n_pos
  omega

theorem buildOutgoingStarSeeds_cost : (buildOutgoingStarSeeds D cert hmst).cost ≤ 100 * (G.m + G.n) := by
  have hp := buildMacroSeeds_cost (outerRadialParams D cert hmst).isMacro
    (outerPrunedGraph D cert hmst).u (outerPrunedGraph D cert hmst).v (fun x => x)
    (outerPrunedGraph D cert hmst).w
  change (buildPhysicalStarMin D cert hmst).cost ≤ G.n + 28 * (outerPrunedGraph D cert hmst).m+1 at hp
  have hi := buildIndexedSeeds_cost (fun x : Fin (Fintype.card (AugState D cert hmst)) => x)
    (outgoingStarValues D cert hmst (buildPhysicalStarMin D cert hmst).val)
  have hm := outerPrunedGraph_m_le D cert hmst
  have hn := card_augState_le D cert hmst
  unfold buildOutgoingStarSeeds
  simp only [Comp.bind_cost']
  have positive:=G.n_pos
  omega

end SSSP.Outer
