import SSSP.Local.ClassifiedEventCopies

/-! Copy classified records through a materialized numeric endpoint table.
All stored fields and both endpoint reads are included in the trace. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
noncomputable def relabelClassifiedEvents {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) : List (ClassifiedJoinRecord grid n) →
      Comp (List (ClassifiedJoinRecord grid m))
  | [] => Comp.pure []
  | e::rest => Comp.bind (copyRelabeledClassifiedEvent mapping e) fun head =>
      Comp.bind (relabelClassifiedEvents mapping rest) fun tail => Comp.emit .arrayWrite (head::tail)

@[simp] theorem relabelClassifiedEvents_length {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (events : List (ClassifiedJoinRecord grid n)) :
    (relabelClassifiedEvents mapping events).val.length=events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih => simp only [relabelClassifiedEvents,Comp.bind_val',Comp.emit_val,List.length_cons,ih]

@[simp] theorem relabelClassifiedEvents_originals {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (events : List (ClassifiedJoinRecord grid n)) :
    (relabelClassifiedEvents mapping events).val.map ClassifiedJoinRecord.original=
      events.map (fun e => (mapping e.original.1,mapping e.original.2.1,e.original.2.2)) := by
  induction events with
  | nil => rfl
  | cons e rest ih => simp only [relabelClassifiedEvents,Comp.bind_val',Comp.emit_val,List.map_cons,
      copyRelabeledClassifiedEvent_original,ih]

@[simp] theorem relabelClassifiedEvents_cost {grid : DoublingGrid} {n m : ℕ}
    (mapping : Fin n → Fin m) (events : List (ClassifiedJoinRecord grid n)) :
    (relabelClassifiedEvents mapping events).cost=13*events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih => simp only [relabelClassifiedEvents,Comp.bind_cost',copyRelabeledClassifiedEvent_cost,
      Comp.emit_cost,List.length_cons,ih]; omega
end SSSP.Local
