import SSSP.Primitives.SFMInitializedComponentOwner

/-! Correctness of the actual constant-time query after component
initialization: the loaded member/owner handles route to the attained
component minimum stored by the executed initializer. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace RegisterDyadicState

theorem initializeComponent_findMin {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (space : state.arena.contents.table.written+(2*height+1) ≤ state.arenaCapacity)
    (starts : base ≤ id.val) (ends : high.val ≤ base+2^height)
    (i : Fin slots) (lower : id.val ≤ i.val) (upper : i.val < high.val)
    (finished : RegisterDyadicState capacity slots k live)
    (run : (state.initializeComponent id high root fuel tree fuel_eq).val=some finished) :
    (∃ j : Fin slots,id.val ≤ j.val ∧ j.val < high.val ∧
      (finished.findMin i).val.denote=(state.keys.entry j).denote) ∧
    (∀ j : Fin slots,id.val ≤ j.val → j.val < high.val →
      (finished.findMin i).val.denote ≤ (state.keys.entry j).denote) := by
  obtain ⟨other,otherRun,highEq,attained,minimum⟩ := state.initializeComponent_minimum id high root fuel tree
    fuel_eq space (by omega) starts ends
  have same : other=finished := Option.some.inj (otherRun.symm.trans run)
  subst other
  have owner := state.initializeComponent_owner id high root fuel tree fuel_eq space (by omega)
    starts ends i lower upper finished run
  have value : (finished.findMin i).val=finished.descriptorMinimum.entry id := by
    rw [findMin_val,←descId_val,owner]
  rw [value]
  exact ⟨attained,minimum⟩

end RegisterDyadicState
end SSSP.Primitives
