import SSSP.Model.While

/-! Compositional cost refinements for explicit bounded and unbounded loops. -/
set_option autoImplicit false
namespace SSSP.Model.Comp
variable {α β : Type}

structure RefinesWith (factor : ℕ) (credit : α→ℕ) (actual reference : Comp α) : Prop where
  val_eq : actual.val=reference.val
  cost_le : actual.cost+credit actual.val≤factor*reference.cost

theorem RefinesWith.forget {factor : ℕ} {credit : α→ℕ} {actual reference : Comp α}
    (h : RefinesWith factor credit actual reference) : Refines factor actual reference :=
  ⟨h.val_eq,by have hc:=h.cost_le;omega⟩

theorem RefinesWith.bind {factor : ℕ} {credit : β→ℕ} {actual reference : Comp α}
    (h : Refines factor actual reference) (f g : α→Comp β)
    (hnext : ∀s,RefinesWith factor credit (f s) (g s)) :
    RefinesWith factor credit (Comp.bind actual f) (Comp.bind reference g) := by
  constructor
  · simp only [Comp.bind_val',h.val_eq,(hnext reference.val).val_eq]
  · simp only [Comp.bind_cost',Comp.bind_val',h.val_eq]
    have hp := h.cost_le
    have hn := (hnext reference.val).cost_le
    nlinarith only [hp,hn]

def loopCredit (credit : ℕ) : β⊕α→ℕ
  | .inl _ =>credit
  | .inr _ =>0

theorem whileFuel_refines_with (factor credit : ℕ) (positive : 1≤factor)
    (actualStep referenceStep : α→Comp (β⊕α)) (actualZero referenceZero : α→Comp β)
    (hstep : ∀s,RefinesWith factor (loopCredit credit) (actualStep s) (referenceStep s))
    (hzero : ∀s,RefinesWith factor (fun _ =>credit) (actualZero s) (referenceZero s)) :
    ∀fuel s,RefinesWith factor (fun _ =>credit)
      (whileFuel actualStep actualZero fuel s) (whileFuel referenceStep referenceZero fuel s) := by
  intro fuel
  induction fuel with
  | zero =>intro s;exact hzero s
  | succ fuel ih =>
    intro s
    rw [whileFuel,whileFuel]
    cases hs : (referenceStep s).val with
    | inl result =>
      have ha := (hstep s).val_eq.trans hs
      simp only [ha,hs,Comp.emit_val]
      constructor
      · rfl
      · have hc := (hstep s).cost_le
        simp only [ha,loopCredit,Comp.cost] at hc
        simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
        nlinarith
    | inr next =>
      have ha := (hstep s).val_eq.trans hs
      simp only [ha,hs,Comp.emit_val]
      have hn := ih next
      constructor
      · exact hn.val_eq
      · have hp := (hstep s).cost_le
        simp only [ha,loopCredit,Nat.add_zero] at hp
        have hc := Nat.add_le_add hp hn.cost_le
        simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
        simp only [Comp.cost] at hc
        nlinarith
end SSSP.Model.Comp
