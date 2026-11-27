import SSSP.Outer.OuterGridConstruction

/-! Recorded operation count of the Lemma 8.4 grid construction `buildOuterGridInputs`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

theorem Comp.bind_cost_le_uniform {α β : Type} (c : Comp α) (f : α → Comp β) {A B : ℕ}
    (hc : c.cost ≤ A) (hf : ∀ x, (f x).cost ≤ B) : (Comp.bind c f).cost ≤ A + B := by
  rw [Comp.bind_cost']; exact Nat.add_le_add hc (hf _)

private theorem cost_le_hundred {α : Type} {run : Comp α} {bound : ℕ}
    (h : run.cost≤bound) : run.cost≤100*bound :=by omega

private theorem bind_cost_le_hundred {α β : Type} (run : Comp α) (next : α→Comp β) {A B : ℕ}
    (hr : run.cost≤100*A) (hn : ∀x,(next x).cost≤100*B) :
    (Comp.bind run next).cost≤100*(A+B) :=by
  rw [Comp.bind_cost']
  have h:=hn run.val
  omega

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem outer_numBlocks_le : (outerRadialParams D cert hmst).numBlocks ≤ 4 * G.n := by
  have h1 : (outerRadialParams D cert hmst).numBlocks ≤
      Fintype.card (StateVertex (outerRadialParams D cert hmst)) := by
    unfold RadialParams.numBlocks
    exact Fintype.card_quotient_le _
  have h2 := (outerRadialParams D cert hmst).card_stateVertex_le
  have hn : (outerPrunedGraph D cert hmst).n = G.n := rfl
  omega

theorem buildOuterNameRanges_cost_uniform {nb k : ℕ} {aligned : Fin nb → Bool}
    {entry : Fin nb → Option (Fin k × ℝ)} {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}
    (H : OuterSupportInputs D cert aligned entry scale names)
    (S : OuterSupportGrid D cert aligned entry scale names) :
    (buildOuterNameRanges D cert H S).cost ≤
      100 * (k * (3 * outerFExp D cert +
        10 * (Nat.clog 2 ((5 * outerFExp D cert + 1) * (D.cutEdges.card + k) + 2) + 1) + 7)) := by
  have h := buildOuterNameRanges_cost D cert H S
  have hlen : S.supports.length ≤ D.cutEdges.card + k := by
    rw [S.supports_eq, List.length_append, corridorSupports_length]
    have := nameSupports_length D cert S.lo names
    omega
  have hg : S.grid.len ≤ (5 * outerFExp D cert + 1) * (D.cutEdges.card + k) :=
    S.grid_len.trans (Nat.mul_le_mul_left _ hlen)
  have hc : Nat.clog 2 (S.grid.len + 2) ≤
      Nat.clog 2 ((5 * outerFExp D cert + 1) * (D.cutEdges.card + k) + 2) :=
    Nat.clog_mono_right 2 (by omega)
  refine h.trans (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left k ?_))
  omega

/-- Raw recorded cost of the traced grid construction. -/
theorem buildOuterGridInputs_cost (th : AugState D cert hmst → WithTop ℝ)
    (hth : th = augTheta D cert hmst) :
    let c := outerFExp D cert
    let k := cert.dict.length
    let nb := (outerRadialParams D cert hmst).numBlocks
    let len := D.cutEdges.card + k
    (buildOuterGridInputs D cert hmst th hth).cost ≤
      100 * (1100 * G.m + 1200 * G.n + 1200 * nb + 3 + 2 * k + 46 * Fintype.card (AugState D cert hmst) +
        k * ((Nat.log 2 nb + 1) * (2 * c + 1) + 9) +
        (6 + 3 * c) * k + (3 * Nat.clog 2 (len + 2) * len + (15 + 25 * c) * len) +
        k * (3 * c + 10 * (Nat.clog 2 ((5 * c + 1) * len + 2) + 1) + 7) +
        nb * (5 * Nat.clog 2 (5 * c + 3) + 13)) := by
  intro c k nb len
  have hPm := outerPrunedGraph_m_le D cert hmst
  have hchain : (buildOuterGridInputs D cert hmst th hth).cost ≤
      100 * (((nb + 1 + 21 * Fintype.card (AugState D cert hmst)) +
      ((nb + 1 + 21 * Fintype.card (AugState D cert hmst)) +
      ((nb + 1 + 4 * Fintype.card (AugState D cert hmst)) +
      (400 * (G.m + G.n) +
      (600 * (G.m + G.n) +
      ((k + 16 * (outerPrunedGraph D cert hmst).m) +
      (17 * nb +
      ((1130 * nb + k * ((Nat.log 2 nb + 1) * (2 * c + 1) + 9)) +
      ((10 * nb + (6 + 3 * c) * k + 5 * G.m +
        (3 * Nat.clog 2 (len + 2) * len + (15 + 25 * c) * len)) +
      (k * (3 * c + 10 * (Nat.clog 2 ((5 * c + 1) * len + 2) + 1) + 7) +
      (nb * (5 * Nat.clog 2 (5 * c + 3) + 13) + 0)))))))))))) := by
    change (buildOuterGridPreparation D cert hmst th hth).cost ≤ _
    unfold buildOuterGridPreparation
    refine bind_cost_le_hundred _ _ (by rw [certifyComp_cost]; have h:=buildOuterThetaArgmin_cost D cert hmst th; dsimp only [nb]; omega)
      (fun thetaT => ?_)
    refine bind_cost_le_hundred _ _ (by rw [certifyComp_cost]; have h:=buildOuterScaleArgmin_cost D cert hmst; dsimp only [nb]; omega)
      (fun scaleT => ?_)
    refine bind_cost_le_hundred _ _ (by rw [certifyComp_cost, buildOuterBlockCounts_cost];omega)
      (fun counts => ?_)
    refine bind_cost_le_hundred _ _ (by rw [certifyComp_cost]; exact cost_le_hundred (buildOuterIncomingWitnesses_cost D cert hmst))
      (fun inc => ?_)
    refine bind_cost_le_hundred _ _ (by rw [certifyComp_cost]; exact cost_le_hundred (buildOuterOutgoingWitnesses_cost D cert hmst))
      (fun out => ?_)
    refine bind_cost_le_hundred _ _ (by rw [certifyComp_cost]; exact cost_le_hundred (buildOuterNameTable_cost D cert hmst))
      (fun names => ?_)
    refine bind_cost_le_hundred _ _ (cost_le_hundred (buildOuterBlockNames_cost D cert hmst _ _ _ _ _ _ _ _ _ _))
      (fun entries => ?_)
    refine bind_cost_le_hundred _ _ (by rw [certifyComp_cost]; exact buildOuterAlignment_cost_reference D cert _ _ _ _)
      (fun align => ?_)
    dsimp only
    refine bind_cost_le_hundred _ _ (buildOuterSupportGrid_cost D cert _ _ _ _ _) (fun S => ?_)
    refine bind_cost_le_hundred _ _ (buildOuterNameRanges_cost_uniform D cert _ S) (fun ranges => ?_)
    refine bind_cost_le_hundred _ _ (buildOuterCutoffs_cost_coarse D cert _ S ranges) (fun cutoffs => ?_)
    simp only [Comp.pure_cost, le_refl]
  have hnb := outer_numBlocks_le D cert hmst
  omega

end SSSP.Outer
