import SSSP.Local.WindowClassifiedEvents

/-! Stored event-list copies and endpoint relabeling preserve computed grid
classes and real weights. These passes perform no real arithmetic. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

noncomputable def appendClassifiedEvents {grid : DoublingGrid} {n : ℕ} :
    List (ClassifiedJoinRecord grid n) → List (ClassifiedJoinRecord grid n) →
      Comp (List (ClassifiedJoinRecord grid n))
  | [], tail => Comp.pure tail
  | e :: rest, tail => Comp.bind (Comp.emit .arrayRead e) fun head =>
      Comp.bind (appendClassifiedEvents rest tail) fun suffix => Comp.emit .arrayWrite (head :: suffix)

@[simp] theorem appendClassifiedEvents_val {grid : DoublingGrid} {n : ℕ}
    (front tail : List (ClassifiedJoinRecord grid n)) :
    (appendClassifiedEvents front tail).val = front ++ tail := by
  induction front with
  | nil => rfl
  | cons e rest ih => simp only [appendClassifiedEvents, Comp.bind_val', Comp.emit_val, ih, List.cons_append]

@[simp] theorem appendClassifiedEvents_cost {grid : DoublingGrid} {n : ℕ}
    (front tail : List (ClassifiedJoinRecord grid n)) :
    (appendClassifiedEvents front tail).cost = 2*front.length := by
  induction front with
  | nil => rfl
  | cons e rest ih =>
    simp only [appendClassifiedEvents, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, ih, List.length_cons]
    omega

noncomputable def copyRelabeledClassifiedEvent {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (e : ClassifiedJoinRecord grid n) : Comp (ClassifiedJoinRecord grid m) :=
  let oldSource := Comp.emit .arrayRead e.original.1
  let oldTarget := Comp.emit .arrayRead e.original.2.1
  let source := Comp.emit .arrayRead (mapping oldSource.val)
  let target := Comp.emit .arrayRead (mapping oldTarget.val)
  let weight := Comp.emit .arrayRead e.original.2.2
  let classID := Comp.emit .arrayRead e.classID
  let lower := Comp.emit .arrayRead e.lower
  let fields := Comp.emitN .arrayWrite 5 (source.val,target.val,weight.val,classID.val,lower.val)
  { val := {
      original := (fields.val.1, fields.val.2.1, fields.val.2.2.1)
      classID := fields.val.2.2.2.1
      lower := fields.val.2.2.2.2
      lower_eq := e.lower_eq
      lower_le := e.lower_le
      upper_lt := e.upper_lt }
    trace := oldSource.trace ++ oldTarget.trace ++ source.trace ++ target.trace ++
      weight.trace ++ classID.trace ++ lower.trace ++ fields.trace }

@[simp] theorem copyRelabeledClassifiedEvent_original {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (e : ClassifiedJoinRecord grid n) :
    (copyRelabeledClassifiedEvent mapping e).val.original =
      (mapping e.original.1, mapping e.original.2.1, e.original.2.2) := rfl

@[simp] theorem copyRelabeledClassifiedEvent_class {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (e : ClassifiedJoinRecord grid n) :
    (copyRelabeledClassifiedEvent mapping e).val.classID = e.classID := rfl

@[simp] theorem copyRelabeledClassifiedEvent_cost {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (e : ClassifiedJoinRecord grid n) :
    (copyRelabeledClassifiedEvent mapping e).cost = 12 := rfl

end SSSP.Local
