import SSSP.Routing.StoredSampleRecords

/-! Copy a bounded input prefix while traversing the original list once. The
`take` expression appears only in the erased value certificate. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model

private def copyInputPrefix {α : Type} : (values : List α) → (k : ℕ) → k≤values.length →
    Array α → Comp (Array α)
  | _,0,_,out =>Comp.pure out
  | [],k+1,h,_ =>False.elim (by simp at h)
  | value::rest,k+1,h,out =>
    Comp.bind (Comp.emit .arrayRead value) fun value =>
    Comp.bind (Comp.emit .arrayWrite (out.push value)) fun next =>
      copyInputPrefix rest k (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using h) next

private theorem copyInputPrefix_val {α : Type} (values : List α) (k : ℕ)
    (hk : k≤values.length) (out : Array α) :
    (copyInputPrefix values k hk out).val.toList=out.toList++values.take k := by
  induction k generalizing values out with
  | zero =>simp [copyInputPrefix]
  | succ k ih =>
    cases values with
    | nil =>simp at hk
    | cons value rest =>
      simp only [copyInputPrefix,Comp.bind_val',Comp.emit_val,ih,Array.toList_push,
        List.take_succ_cons,List.append_assoc,List.singleton_append]

private theorem copyInputPrefix_cost {α : Type} (values : List α) (k : ℕ)
    (hk : k≤values.length) (out : Array α) : (copyInputPrefix values k hk out).cost=2*k := by
  induction k generalizing values out with
  | zero =>simp [copyInputPrefix]
  | succ k ih =>
    cases values with
    | nil =>simp at hk
    | cons value rest =>
      simp only [copyInputPrefix,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih]
      omega

noncomputable def buildSampleInputPrefix {α : Type} (values : List α) (k : ℕ)
    (hk : k≤values.length) : Comp {out : Array α //out.toList=values.take k} :=
  let initial :=Comp.emit .arrayWrite (#[] : Array α)
  let run :=copyInputPrefix values k hk initial.val
  ⟨⟨run.val,by simpa only [run,initial,Comp.emit_val,Array.toList_empty,List.nil_append]
    using copyInputPrefix_val values k hk initial.val⟩,initial.trace++run.trace⟩

@[simp] theorem buildSampleInputPrefix_cost {α : Type} (values : List α) (k : ℕ)
    (hk : k≤values.length) : (buildSampleInputPrefix values k hk).cost=2*k+1 := by
  change ([Op.arrayWrite]++(copyInputPrefix values k hk #[]).trace).length=_
  rw [List.length_append]
  change 1+(copyInputPrefix values k hk #[]).cost=_
  rw [copyInputPrefix_cost]
  omega
end SSSP.Routing
