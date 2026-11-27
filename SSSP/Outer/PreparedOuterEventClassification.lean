import SSSP.Outer.OuterGridConstruction
import SSSP.Outer.OuterEventClassification
import SSSP.Primitives.DependentTableCounts

/-! Read the actual per-block minimum-attachment records and their retained
names from grid preparation. Classify their finite values through the returned
name-range cache. The state ID and value are retained with each class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

structure PreparedOuterMinimumEvent (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) where
  event : Option (OuterNamedJoinRecord D cert
    (n := Fintype.card (AugState D cert hmst)) p.support)
  present : event.isSome = (p.minimum B).isSome
  origin : ∀ e, event = some e → p.minimum B = some (e.original.2.2, e.original.1)

noncomputable def readPreparedOuterMinimumEvent (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    Comp (PreparedOuterMinimumEvent p B) := by
  let minimum := Comp.emitN .arrayRead 3 (p.minimum B)
  let name := Comp.emitN .arrayRead 3 (p.entry B)
  let branch := Comp.emitN .branch 2 (minimum.val, name.val)
  let out : PreparedOuterMinimumEvent p B := match hm : branch.val.1, hn : branch.val.2 with
    | none, _ => {
        event := none
        present := by change false = (p.minimum B).isSome; rw [show p.minimum B = none from hm]; rfl
        origin := by intro e he; cases he }
    | some (w, i), none => by
        exact False.elim (by
          have hp := p.minimum_present B
          have hm' : p.minimum B = some (w, i) := hm
          have hn' : p.entry B = none := hn
          rw [hm', hn'] at hp
          cases hp)
    | some (w, i), some (idx, a) => by
        have hm' : p.minimum B = some (w, i) := hm
        have hn' : p.entry B = some (idx, a) := hn
        let e : OuterNamedJoinRecord D cert (n := Fintype.card (AugState D cert hmst)) p.support := {
          original := (i, i, w)
          name := idx
          supported := by
            obtain ⟨l, hl, ha, hlo, hhi⟩ := p.minimum_supported B w i idx a hm' hn'
            exact ⟨l, a, hl, ha, hlo, hhi⟩ }
        exact {
          event := some e
          present := by rw [hm']; rfl
          origin := by
            intro e' he
            cases Option.some.inj he
            exact hm' }
  exact { val := out, trace := minimum.trace ++ name.trace ++ branch.trace }

@[simp] theorem readPreparedOuterMinimumEvent_cost (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (readPreparedOuterMinimumEvent p B).cost = 8 := by
  simp [readPreparedOuterMinimumEvent, Comp.cost, Comp.emitN]

/-- Classify a finite stored minimum; infinite minima remain absent. -/
noncomputable def classifyPreparedOuterMinimum (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    Comp (Option (ClassifiedJoinRecord p.support.grid (Fintype.card (AugState D cert hmst)))) :=
  Comp.bind (readPreparedOuterMinimumEvent p B) fun input =>
    match input.event with
    | none => Comp.pure none
    | some e => Comp.map (fun out => some out.val)
        (classifyOuterNamedJoinRecord p.support p.ranges e)

theorem classifyPreparedOuterMinimum_present (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (classifyPreparedOuterMinimum p B).val.isSome = (p.minimum B).isSome := by
  simp only [classifyPreparedOuterMinimum, Comp.bind_val']
  have hp := (readPreparedOuterMinimumEvent p B).val.present
  cases he : (readPreparedOuterMinimumEvent p B).val.event <;> simpa [he, Comp.pure_val] using hp

theorem classifyPreparedOuterMinimum_origin (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (out : ClassifiedJoinRecord p.support.grid (Fintype.card (AugState D cert hmst)))
    (hout : (classifyPreparedOuterMinimum p B).val = some out) :
    augTheta D cert hmst ((outerStateEquiv D cert hmst).symm out.original.1) =
      (out.original.2.2 : WithTop ℝ) := by
  simp only [classifyPreparedOuterMinimum, Comp.bind_val'] at hout
  cases he : (readPreparedOuterMinimumEvent p B).val.event with
  | none => simp [he, Comp.pure_val] at hout
  | some record =>
    simp only [he, Comp.map_val] at hout
    have hsame := Option.some.inj hout
    have horiginal := (classifyOuterNamedJoinRecord p.support p.ranges record).val.property
    have hminimum := (readPreparedOuterMinimumEvent p B).val.origin record he
    rw [← horiginal, hsame] at hminimum
    exact p.minimum_theta B _ _ hminimum

theorem classifyPreparedOuterMinimum_cost (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    (classifyPreparedOuterMinimum p B).cost ≤
      38+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1) := by
  simp only [classifyPreparedOuterMinimum, Comp.bind_cost', readPreparedOuterMinimumEvent_cost]
  cases he : (readPreparedOuterMinimumEvent p B).val.event with
  | none => simp only [Comp.pure_cost]; omega
  | some e =>
    have hc := classifyOuterNamedJoinRecord_cost p.support p.ranges e
    change 8 + (classifyOuterNamedJoinRecord p.support p.ranges e).cost ≤ _
    omega

theorem classifyPreparedOuterMinimum_arithmeticBound (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    Comp.ArithmeticBound (classifyPreparedOuterMinimum p B)
      (27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1))
      (27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) := by
  constructor
  · change Comp.operationCount .realAdd (classifyPreparedOuterMinimum p B) ≤ _
    rw [classifyPreparedOuterMinimum, Comp.operationCount_bind]
    have hread : Comp.operationCount .realAdd (readPreparedOuterMinimumEvent p B) = 0 := rfl
    rw [hread, Nat.zero_add]
    cases he : (readPreparedOuterMinimumEvent p B).val.event with
    | none => simp
    | some e =>
      rw [Comp.operationCount_map]
      exact (classifyOuterNamedJoinRecord_arithmeticBound p.support p.ranges e).additions_le
  · change Comp.operationCount .realCompare (classifyPreparedOuterMinimum p B) ≤ _
    rw [classifyPreparedOuterMinimum, Comp.operationCount_bind]
    have hread : Comp.operationCount .realCompare (readPreparedOuterMinimumEvent p B) = 0 := rfl
    rw [hread, Nat.zero_add]
    cases he : (readPreparedOuterMinimumEvent p B).val.event with
    | none => simp
    | some e =>
      rw [Comp.operationCount_map]
      exact (classifyOuterNamedJoinRecord_arithmeticBound p.support p.ranges e).comparisons_le

noncomputable def buildPreparedOuterMinimumClasses (p : OuterGridPreparation D cert hmst) :=
  buildDependentTable (classifyPreparedOuterMinimum p)

theorem buildPreparedOuterMinimumClasses_present (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    ((buildPreparedOuterMinimumClasses p).val B).isSome = (p.minimum B).isSome := by
  rw [buildPreparedOuterMinimumClasses, buildDependentTable_val]
  exact classifyPreparedOuterMinimum_present p B

theorem buildPreparedOuterMinimumClasses_origin (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (out : ClassifiedJoinRecord p.support.grid (Fintype.card (AugState D cert hmst)))
    (hout : (buildPreparedOuterMinimumClasses p).val B = some out) :
    augTheta D cert hmst ((outerStateEquiv D cert hmst).symm out.original.1) =
      (out.original.2.2 : WithTop ℝ) := by
  rw [buildPreparedOuterMinimumClasses, buildDependentTable_val] at hout
  exact classifyPreparedOuterMinimum_origin p B out hout

theorem buildPreparedOuterMinimumClasses_arithmeticBound (p : OuterGridPreparation D cert hmst) :
    Comp.ArithmeticBound (buildPreparedOuterMinimumClasses p)
      ((27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * (outerRadialParams D cert hmst).numBlocks)
      ((27+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * (outerRadialParams D cert hmst).numBlocks) :=
  buildDependentTable_arithmeticBound (classifyPreparedOuterMinimum p) _ _
    (classifyPreparedOuterMinimum_arithmeticBound p)

theorem buildPreparedOuterMinimumClasses_cost (p : OuterGridPreparation D cert hmst) :
    (buildPreparedOuterMinimumClasses p).cost ≤
      (40+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) *
        (outerRadialParams D cert hmst).numBlocks := by
  have hs : ∀ blocks : List (Fin (outerRadialParams D cert hmst).numBlocks),
      (blocks.map fun B => (classifyPreparedOuterMinimum p B).cost).sum ≤
        (38+32*(Nat.clog 2 (5 * outerFExp D cert + 3) + 1)) * blocks.length := by
    intro blocks
    induction blocks with
    | nil => rfl
    | cons B rest ih =>
      have hc := classifyPreparedOuterMinimum_cost p B
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  unfold buildPreparedOuterMinimumClasses
  rw [buildDependentTable_cost]
  have hh := hs (List.finRange (outerRadialParams D cert hmst).numBlocks)
  simp only [List.length_finRange] at hh
  nlinarith

end SSSP.Outer
