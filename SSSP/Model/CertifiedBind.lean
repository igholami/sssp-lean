import SSSP.Model.CostModel

/-! Retain equality to the returned data as an erased certificate in a bind. -/
set_option autoImplicit false
namespace SSSP.Model.Comp
variable {α β : Type}

def bindCertified (run : Comp α) (next : (value : α)→value=run.val→Comp β) : Comp β :=
  let rest := next run.val rfl
  ⟨rest.val,run.trace++rest.trace⟩

@[simp] theorem bindCertified_val (run : Comp α) (next : (value : α)→value=run.val→Comp β) :
    (bindCertified run next).val=(next run.val rfl).val := rfl

@[simp] theorem bindCertified_cost (run : Comp α) (next : (value : α)→value=run.val→Comp β) :
    (bindCertified run next).cost=run.cost+(next run.val rfl).cost := List.length_append
end SSSP.Model.Comp
