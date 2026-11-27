import SSSP.Outer.PrunedEdgeConstruction

/-! Radial pruning driven by a returned owner-coordinate array. The semantic
coordinate appears only in the correctness certificate, never in the scan. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

noncomputable def testOuterPrunedEdgeFromCoordinates
    (coordinate : Fin G.n → ℝ) (e : Fin G.m) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (isOuterMacro D cert e)) fun macroFlag =>
  Comp.bind (Comp.emit .branch macroFlag) fun isMacro =>
    if isMacro then Comp.pure true else
      Comp.bind (Comp.emit .arrayRead (coordinate (G.u e))) fun left =>
      Comp.bind (Comp.emit .arrayRead (coordinate (G.v e))) fun right =>
      Comp.bind (Comp.realAdd left right) fun sum =>
      Comp.bind (Comp.emit .arrayRead (dEdge D cert e)) fun detour =>
      Comp.bind (Comp.realAdd sum detour) fun bound =>
      Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight =>
        Comp.realLe weight bound

theorem testOuterPrunedEdgeFromCoordinates_val
    (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) (e : Fin G.m) :
    (testOuterPrunedEdgeFromCoordinates D cert coordinate e).val = keepOuterPrunedEdge D cert e := by
  simp only [testOuterPrunedEdgeFromCoordinates, Comp.bind_val', Comp.emit_val,
    Comp.realAdd_val, hc]
  cases h : isOuterMacro D cert e <;>
    simp [h, keepOuterPrunedEdge, Comp.realLe, Comp.emit_val] <;> rfl

theorem testOuterPrunedEdgeFromCoordinates_cost
    (coordinate : Fin G.n → ℝ) (e : Fin G.m) :
    (testOuterPrunedEdgeFromCoordinates D cert coordinate e).cost ≤ 9 := by
  unfold testOuterPrunedEdgeFromCoordinates
  cases h : isOuterMacro D cert e <;>
    simp [Comp.bind_cost', Comp.emit_cost, Comp.emit_val, h, Comp.realAdd_cost,
      Comp.realLe_cost, Comp.pure_cost]

noncomputable def scanOuterPrunedEdgesFromCoordinates (coordinate : Fin G.n → ℝ) :
    List (Fin G.m) → Comp (List (Fin G.m))
  | [] => Comp.pure []
  | e :: es =>
      Comp.bind (testOuterPrunedEdgeFromCoordinates D cert coordinate e) fun keep =>
      Comp.bind (Comp.emit .branch keep) fun keep' =>
      Comp.bind (scanOuterPrunedEdgesFromCoordinates coordinate es) fun tail =>
        if keep' then Comp.emit .arrayWrite (e :: tail) else Comp.pure tail

theorem scanOuterPrunedEdgesFromCoordinates_val (coordinate : Fin G.n → ℝ)
    (hc : ∀ v, coordinate v = J D cert v) (es : List (Fin G.m)) :
    (scanOuterPrunedEdgesFromCoordinates D cert coordinate es).val =
      es.filter (keepOuterPrunedEdge D cert) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [scanOuterPrunedEdgesFromCoordinates, Comp.bind_val', Comp.emit_val,
        testOuterPrunedEdgeFromCoordinates_val D cert coordinate hc]
      cases h : keepOuterPrunedEdge D cert e <;> simp [h, ih]

theorem scanOuterPrunedEdgesFromCoordinates_cost (coordinate : Fin G.n → ℝ)
    (es : List (Fin G.m)) :
    (scanOuterPrunedEdgesFromCoordinates D cert coordinate es).cost ≤ 11 * es.length := by
  induction es with
  | nil => simp [scanOuterPrunedEdgesFromCoordinates, Comp.pure_cost]
  | cons e es ih =>
      have he := testOuterPrunedEdgeFromCoordinates_cost D cert coordinate e
      simp only [scanOuterPrunedEdgesFromCoordinates, Comp.bind_cost', Comp.emit_val,
        Comp.emit_cost, List.length_cons]
      cases (testOuterPrunedEdgeFromCoordinates D cert coordinate e).val <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Comp.emit_cost, Comp.pure_cost] <;> omega

noncomputable def buildOuterPrunedEdgesFromCoordinates
    (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    Comp { edges : List (Fin G.m) // edges = outerPrunedEdgeList D cert } :=
  let result := scanOuterPrunedEdgesFromCoordinates D cert coordinate (List.finRange G.m)
  ⟨⟨result.val, scanOuterPrunedEdgesFromCoordinates_val D cert coordinate hc _⟩,
    result.trace⟩

theorem buildOuterPrunedEdgesFromCoordinates_cost
    (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    (buildOuterPrunedEdgesFromCoordinates D cert coordinate hc).cost ≤ 11 * G.m := by
  exact (scanOuterPrunedEdgesFromCoordinates_cost D cert coordinate (List.finRange G.m)).trans
    (by simp)

/-- The entire coordinate computation is sequenced before the pruning scan.
Its returned array supplies every coordinate read by the scan. -/
noncomputable def computeCoordinatesAndPrune
    (coordinates : Comp { coordinate : Fin G.n → ℝ // ∀ v, coordinate v = J D cert v }) :
    Comp { edges : List (Fin G.m) // edges = outerPrunedEdgeList D cert } :=
  Comp.bind coordinates fun coordinate =>
    buildOuterPrunedEdgesFromCoordinates D cert coordinate.val coordinate.property

theorem computeCoordinatesAndPrune_cost
    (coordinates : Comp { coordinate : Fin G.n → ℝ // ∀ v, coordinate v = J D cert v }) :
    (computeCoordinatesAndPrune D cert coordinates).cost ≤ coordinates.cost + 11 * G.m := by
  simp only [computeCoordinatesAndPrune, Comp.bind_cost']
  exact Nat.add_le_add_left (buildOuterPrunedEdgesFromCoordinates_cost D cert
    coordinates.val.val coordinates.val.property) _

end SSSP.Outer
