import SSSP.Auxiliary.Chronology

/-! Actual comparison-addition processing of the capped external exits emitted
by an auxiliary atom. The input index records already constructed lookup arrays. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Runtime lookup arrays used by the external-exit interpreter. -/
structure OwnerExitIndex where
  upper : Fin (auxGraph D cert).n → ℝ
  lower : Fin (auxGraph D cert).n → ℝ
  piece : Fin (auxGraph D cert).n → Fin (auxGraph D cert).n
  atom : Fin (auxGraph D cert).n → Fin (auxGraph D cert).n
  internal : Fin (auxGraph D cert).m → Bool
  upper_eq : ∀ v, upper v = auxR D cert v
  lower_eq : ∀ v, lower v = auxr D cert v
  piece_eq : ∀ v, piece v = graphPieceRep D cert v
  atom_eq : ∀ v, atom v = atomRep D cert v
  internal_eq : ∀ e, internal e = true ↔ e ∈ atomEdgeSet D cert

/-- Other endpoint of an incident auxiliary edge. -/
noncomputable def ownerExitHead (u : Fin (auxGraph D cert).n)
    (e : Fin (auxGraph D cert).m) : Fin (auxGraph D cert).n :=
  if (auxGraph D cert).u e = u then (auxGraph D cert).v e else (auxGraph D cert).u e

theorem ownerExitHead_step {u : Fin (auxGraph D cert).n} {e : Fin (auxGraph D cert).m}
    (he : e ∈ (auxGraph D cert).adj u) :
    (auxGraph D cert).toMultigraph.EdgeStep u (ownerExitHead D cert u e) e := by
  obtain hu | hv := (auxGraph D cert).adj_mem u e |>.mp he
  · simp only [ownerExitHead, hu, ↓reduceIte]
    exact Or.inl ⟨hu, rfl⟩
  · by_cases hu : (auxGraph D cert).u e = u
    · simp only [ownerExitHead, hu, ↓reduceIte]
      exact Or.inl ⟨hu, rfl⟩
    · simp only [ownerExitHead, hu, ↓reduceIte]
      exact Or.inr ⟨rfl, hv⟩

private theorem comp_bind_cost_bound {α β : Type} (c : Comp α) (f : α → Comp β)
    (A B : ℕ) (hc : c.cost ≤ A) (hf : ∀ a, (f a).cost ≤ B) :
    (Comp.bind c f).cost ≤ A + B := by
  simp only [Comp.bind_cost']
  exact Nat.add_le_add hc (hf c.val)

noncomputable def ownerExitDirection {n : ℕ} (p1 p2 : Fin n) (upper lower : ℝ) : Comp Bool :=
  Comp.bind (Comp.emit .wordCmp (decide (p1 = p2))) fun samePiece =>
    if samePiece then Comp.pure true else
      Comp.bind (Comp.doubleReal 4 upper) fun sixteenUpper => Comp.realLt sixteenUpper lower

private theorem ownerExitDirection_cost {n : ℕ} (p1 p2 : Fin n) (upper lower : ℝ) :
    (ownerExitDirection p1 p2 upper lower).cost ≤ 24 := by
  unfold ownerExitDirection
  apply comp_bind_cost_bound _ _ 1 23 (by rfl)
  intro samePiece
  cases samePiece
  · simp only [Bool.false_eq_true, ↓reduceIte, Comp.bind_cost', Comp.doubleReal_cost,
      Comp.realLt, Comp.emit_cost]
    omega
  · simp only [↓reduceIte, Comp.pure_cost]; omega

noncomputable def ownerExitOffer {n : ℕ} (v : Fin n) (z weight upper : ℝ) : Comp (Option (Fin n × ℝ)) :=
  Comp.bind (Comp.realAdd z weight) fun candidate =>
  Comp.bind (Comp.realLe candidate upper) fun headOK =>
    if headOK then Comp.pure (some (v, candidate)) else Comp.pure none

private theorem ownerExitOffer_cost {n : ℕ} (v : Fin n) (z weight upper : ℝ) :
    (ownerExitOffer v z weight upper).cost ≤ 2 := by
  unfold ownerExitOffer
  apply comp_bind_cost_bound _ _ 1 1 (by rfl)
  intro candidate
  apply comp_bind_cost_bound _ _ 1 0 (by rfl)
  intro headOK
  cases headOK <;> rfl

noncomputable def ownerExitAfterRoot {n : ℕ} (v p1 p2 : Fin n)
    (z upperTail upperHead lowerHead weight : ℝ) : Comp (Option (Fin n × ℝ)) :=
  Comp.bind (Comp.realLe 0 z) fun nonneg =>
  Comp.bind (Comp.realLe z upperTail) fun tailOK =>
    if nonneg && tailOK then
      Comp.bind (ownerExitDirection p1 p2 upperTail lowerHead) fun directionOK =>
        if directionOK then ownerExitOffer v z weight upperHead else Comp.pure none
    else Comp.pure none

private theorem ownerExitAfterRoot_cost {n : ℕ} (v p1 p2 : Fin n)
    (z upperTail upperHead lowerHead weight : ℝ) :
    (ownerExitAfterRoot v p1 p2 z upperTail upperHead lowerHead weight).cost ≤ 28 := by
  unfold ownerExitAfterRoot
  apply comp_bind_cost_bound _ _ 1 27 (by rfl)
  intro nonneg
  apply comp_bind_cost_bound _ _ 1 26 (by rfl)
  intro tailOK
  cases nonneg <;> cases tailOK
  all_goals simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte, Comp.pure_cost]
  all_goals first | omega | skip
  apply comp_bind_cost_bound _ _ 24 2 (ownerExitDirection_cost _ _ _ _)
  intro directionOK
  cases directionOK
  · simp only [Bool.false_eq_true, ↓reduceIte, Comp.pure_cost]; omega
  · exact ownerExitOffer_cost _ _ _ _

/-- Test and compute one outside offer, including the allowed orientation and
both endpoint caps. Multiplication by sixteen is four real doublings. -/
noncomputable def checkOwnerExit (I : OwnerExitIndex D cert)
    (u : Fin (auxGraph D cert).n) (e : Fin (auxGraph D cert).m) (z : ℝ) :
    Comp (Option (Fin (auxGraph D cert).n × ℝ)) :=
  Comp.bind (Comp.emitN .arrayRead 2 ((auxGraph D cert).u e, (auxGraph D cert).v e)) fun ends =>
  Comp.bind (Comp.emit .wordCmp (decide (ends.1 = u))) fun isForward =>
    let v := if isForward then ends.2 else ends.1
    Comp.bind (Comp.emitN .arrayRead 7
      (I.internal e, I.piece u, I.piece v, I.upper u, I.upper v, I.lower v, (auxGraph D cert).w e)) fun fields =>
    Comp.bind (Comp.emitN .wordCmp 2 (decide (u = auxRoot D cert ∨ v = auxRoot D cert))) fun rootEnd =>
    if rootEnd || fields.1 then Comp.pure none else
      ownerExitAfterRoot v fields.2.1 fields.2.2.1 z fields.2.2.2.1 fields.2.2.2.2.1
        fields.2.2.2.2.2.1 fields.2.2.2.2.2.2

/-- Every branch uses a bounded number of primitive comparisons, copies, and
additions, independent of the edge lengths and their ratio. -/
theorem checkOwnerExit_cost_le (I : OwnerExitIndex D cert)
    (u : Fin (auxGraph D cert).n) (e : Fin (auxGraph D cert).m) (z : ℝ) :
    (checkOwnerExit D cert I u e z).cost ≤ 42 := by
  unfold checkOwnerExit
  apply comp_bind_cost_bound _ _ 2 40 (by rfl)
  intro ends
  apply comp_bind_cost_bound _ _ 1 39 (by rfl)
  intro isForward
  dsimp only
  apply comp_bind_cost_bound _ _ 7 32 (by rfl)
  intro fields
  apply comp_bind_cost_bound _ _ 2 30 (by rfl)
  intro rootEnd
  cases rootEnd <;> cases hi : fields.1
  all_goals simp only [hi, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, Comp.pure_cost]
  all_goals first | omega | skip
  exact (ownerExitAfterRoot_cost _ _ _ _ _ _ _ _).trans (by omega)

/-- Consume an incident-edge list, prepending each retained offer in constant
time; no complete local emitted array is scanned. -/
noncomputable def scanOwnerExits (I : OwnerExitIndex D cert)
    (u : Fin (auxGraph D cert).n) (z : ℝ) :
    List (Fin (auxGraph D cert).m) → List (Fin (auxGraph D cert).n × ℝ) →
      Comp (List (Fin (auxGraph D cert).n × ℝ))
  | [], offers => Comp.pure offers
  | e :: rest, offers =>
    Comp.bind (checkOwnerExit D cert I u e z) fun offer =>
      match offer with
      | none => scanOwnerExits I u z rest offers
      | some p =>
        Comp.bind (Comp.emit .arrayWrite (p :: offers)) fun offers' =>
          scanOwnerExits I u z rest offers'

/-- All retained incident offers are posted with linear work in the scanned
adjacency length, including each actual cons operation. -/
theorem scanOwnerExits_cost_le (I : OwnerExitIndex D cert)
    (u : Fin (auxGraph D cert).n) (z : ℝ)
    (es : List (Fin (auxGraph D cert).m)) (offers : List (Fin (auxGraph D cert).n × ℝ)) :
    (scanOwnerExits D cert I u z es offers).cost ≤ 43 * es.length := by
  induction es generalizing offers with
  | nil => simp only [scanOwnerExits, Comp.pure_cost, List.length_nil, mul_zero, le_refl]
  | cons e rest ih =>
    have hc := checkOwnerExit_cost_le D cert I u e z
    simp only [scanOwnerExits, Comp.bind_cost', List.length_cons]
    cases hcheck : (checkOwnerExit D cert I u e z).val with
    | none =>
      have hr := ih offers
      dsimp only
      omega
    | some p =>
      simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      have hr := ih (p :: offers)
      omega

end SSSP.Auxiliary
