import SSSP.Outer.OuterGridStages
import SSSP.Local.GridClassificationCounts
import SSSP.Local.WindowClassifiedEvents

/-! Classification of outer join events using the retained per-name ranges.
Only the range attached to the event's stored name is searched. The support
and coverage propositions are erased certificates, not runtime oracles. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  {nb k n : ℕ} {aligned : Fin nb → Bool} {entry : Fin nb → Option (Fin k × ℝ)}
  {scale : Fin nb → ℝ} {names : Fin k → Option ℝ}

/-- A stored join record and the name identifying the support covering its
weight. Endpoints and weight are data; support membership is proof only. -/
structure OuterNamedJoinRecord (S : OuterSupportGrid D cert aligned entry scale names) where
  original : WeightedMergeRecord n
  name : Fin k
  supported : ∃ l a, S.lo name = some l ∧ names name = some a ∧
    l ≤ original.2.2 ∧ original.2.2 ≤ outerF D cert ^ 3 * a

variable {D cert}

theorem OuterNamedJoinRecord.coverage
    {S : OuterSupportGrid D cert aligned entry scale names}
    (record : OuterNamedJoinRecord D cert (n := n) S) :
    ∃ i : Fin S.grid.len, S.grid.base i ≤ record.original.2.2 ∧
      record.original.2.2 < 2 * S.grid.base i := by
  obtain ⟨l, a, hl, ha, hlo, hhi⟩ := record.supported
  apply S.covers (l, outerF D cert ^ 3 * a) _ _ hlo hhi
  rw [S.supports_eq]
  apply List.mem_append_right
  exact List.mem_filterMap.mpr ⟨record.name, List.mem_finRange _, by
    simp [nameSupportSpec, hl, ha]⟩

/-- Retained range fields together with their erased coverage certificate. -/
structure OuterNamedJoinWindow (S : OuterSupportGrid D cert aligned entry scale names)
    (record : OuterNamedJoinRecord D cert (n := n) S) where
  input : WindowedJoinRecord S.grid n
  original_eq : input.original = record.original
  span : input.hi - input.lo ≤ 5 * outerFExp D cert + 1

noncomputable def readOuterNamedJoinWindow
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (record : OuterNamedJoinRecord D cert (n := n) S) :
    Comp (OuterNamedJoinWindow S record) := by
  let nameRun := Comp.emit .arrayRead record.name
  let rangeRun := Comp.emit .arrayRead (ranges nameRun.val).val
  let branch := Comp.emit .branch rangeRun.val
  let out : OuterNamedJoinWindow S record := match he : branch.val with
    | none => by
      exact False.elim (by
        obtain ⟨l, a, hl, ha, _, _⟩ := record.supported
        obtain ⟨i, j, hij, _⟩ := (ranges record.name).property.1 l a hl ha
        have hn : (ranges record.name).val = none := he
        rw [hn] at hij
        cases hij)
    | some (lo, hi) => by
      have hr : (ranges record.name).val = some (lo, hi) := he
      exact {
        input := {
          original := record.original
          lo := lo
          hi := hi
          coverage := by
            obtain ⟨i, hlo, hhi⟩ := record.coverage
            obtain ⟨l, a, hl, ha, hlow, hhigh⟩ := record.supported
            obtain ⟨lo', hi', hr', hbounds⟩ := (ranges record.name).property.1 l a hl ha
            rw [hr] at hr'
            cases hr'
            exact ⟨i, hlo, hhi, hbounds _ hlow hhigh i hlo hhi⟩ }
        original_eq := rfl
        span := (ranges record.name).property.2 lo hi hr }
  exact { val := out, trace := nameRun.trace ++ rangeRun.trace ++ branch.trace }

@[simp] theorem readOuterNamedJoinWindow_cost
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (record : OuterNamedJoinRecord D cert (n := n) S) :
    (readOuterNamedJoinWindow S ranges record).cost = 3 := rfl

/-- Load the range addressed by the actual event name and search only that
range. The original event, its multiplicity and its endpoints are retained. -/
noncomputable def classifyOuterNamedJoinRecord
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (record : OuterNamedJoinRecord D cert (n := n) S) :
    Comp {out : ClassifiedJoinRecord S.grid n // out.original = record.original} :=
  Comp.bind (readOuterNamedJoinWindow S ranges record) fun window =>
    Comp.map (fun out => ⟨out.val, out.property.trans window.original_eq⟩)
      (classifyWindowedJoinRecord S.grid window.input)

theorem classifyOuterNamedJoinRecord_cost
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (record : OuterNamedJoinRecord D cert (n := n) S) :
    (classifyOuterNamedJoinRecord S ranges record).cost ≤
      30+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1) := by
  let window := (readOuterNamedJoinWindow S ranges record).val
  have hlog := Nat.clog_mono_right 2
    (show window.input.hi-window.input.lo+2 ≤ 5*outerFExp D cert+3 by have := window.span; omega)
  have hc := classifyWindowedJoinRecord_cost S.grid window.input
  simp only [classifyOuterNamedJoinRecord, Comp.bind_cost', Comp.map_cost,
    readOuterNamedJoinWindow_cost]
  change 3 + (classifyWindowedJoinRecord S.grid window.input).cost ≤ _
  omega

theorem classifyOuterNamedJoinRecord_arithmeticBound
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (record : OuterNamedJoinRecord D cert (n := n) S) :
    Comp.ArithmeticBound (classifyOuterNamedJoinRecord S ranges record)
      (27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1))
      (27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) := by
  let window := (readOuterNamedJoinWindow S ranges record).val
  have hlog := Nat.clog_mono_right 2
    (show window.input.hi-window.input.lo+2 ≤ 5*outerFExp D cert+3 by have := window.span; omega)
  have hc := classifyWindowedJoinRecord_arithmeticBound S.grid window.input
  constructor
  · have hb : Comp.additionCount (classifyWindowedJoinRecord S.grid window.input)≤
        27+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) :=hc.additions_le.trans (by omega)
    change Comp.operationCount .realAdd (classifyOuterNamedJoinRecord S ranges record) ≤ _
    rw [classifyOuterNamedJoinRecord, Comp.operationCount_bind, Comp.operationCount_map]
    have hread : Comp.operationCount .realAdd (readOuterNamedJoinWindow S ranges record) = 0 := rfl
    rw [hread, Nat.zero_add]
    exact hb
  · have hb : Comp.comparisonCount (classifyWindowedJoinRecord S.grid window.input)≤
        27+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) :=hc.comparisons_le.trans (by omega)
    change Comp.operationCount .realCompare (classifyOuterNamedJoinRecord S ranges record) ≤ _
    rw [classifyOuterNamedJoinRecord, Comp.operationCount_bind, Comp.operationCount_map]
    have hread : Comp.operationCount .realCompare (readOuterNamedJoinWindow S ranges record) = 0 := rfl
    rw [hread, Nat.zero_add]
    exact hb

/-- The batch retains event order and multiplicities. -/
noncomputable def classifyOuterNamedJoinRecords
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r}) :
    List (OuterNamedJoinRecord D cert (n := n) S) → Comp (List (ClassifiedJoinRecord S.grid n))
  | [] => Comp.pure []
  | e :: rest => Comp.bind (classifyOuterNamedJoinRecord S ranges e) fun head =>
      Comp.bind (classifyOuterNamedJoinRecords S ranges rest) fun tail =>
        Comp.emit .arrayWrite (head.val :: tail)

theorem classifyOuterNamedJoinRecords_originals
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (records : List (OuterNamedJoinRecord D cert (n := n) S)) :
    (classifyOuterNamedJoinRecords S ranges records).val.map ClassifiedJoinRecord.original =
      records.map OuterNamedJoinRecord.original := by
  induction records with
  | nil => rfl
  | cons e rest ih =>
    simp only [classifyOuterNamedJoinRecords, Comp.bind_val', Comp.emit_val,
      List.map_cons, ih, (classifyOuterNamedJoinRecord S ranges e).val.property]

theorem classifyOuterNamedJoinRecords_cost
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (records : List (OuterNamedJoinRecord D cert (n := n) S)) :
    (classifyOuterNamedJoinRecords S ranges records).cost ≤
      (31+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * records.length := by
  induction records with
  | nil => rfl
  | cons e rest ih =>
    have he := classifyOuterNamedJoinRecord_cost S ranges e
    simp only [classifyOuterNamedJoinRecords, Comp.bind_cost', Comp.emit_cost,
      List.length_cons]
    nlinarith

theorem classifyOuterNamedJoinRecords_arithmeticBound
    (S : OuterSupportGrid D cert aligned entry scale names)
    (ranges : ∀ idx, {r : Option (ℕ × ℕ) // OuterRangeSpec D cert S.grid S.lo names idx r})
    (records : List (OuterNamedJoinRecord D cert (n := n) S)) :
    Comp.ArithmeticBound (classifyOuterNamedJoinRecords S ranges records)
      ((27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * records.length)
      ((27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * records.length) := by
  induction records with
  | nil => constructor <;> rfl
  | cons e rest ih =>
    have he := classifyOuterNamedJoinRecord_arithmeticBound S ranges e
    constructor
    · simpa only [Comp.additionCount, classifyOuterNamedJoinRecords, Comp.operationCount_bind,
        Comp.operationCount_emit, reduceCtorEq, ↓reduceIte, Nat.add_zero,
        Nat.zero_add, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm] using
          Nat.add_le_add he.additions_le ih.additions_le
    · simpa only [Comp.comparisonCount, classifyOuterNamedJoinRecords, Comp.operationCount_bind,
        Comp.operationCount_emit, reduceCtorEq, ↓reduceIte, Nat.add_zero,
        Nat.zero_add, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm] using
          Nat.add_le_add he.comparisons_le ih.comparisons_le

end SSSP.Outer
