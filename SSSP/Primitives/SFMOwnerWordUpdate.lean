import SSSP.Primitives.SFMOwnerFoldCorrectness

/-! Scalar owner-word semantics of the actual owner-column store. The total
Nat-indexed function below is a specification view only, with zero outside the
allocated node domain. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

noncomputable def ownerWord {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (j : ℕ) : ℕ :=
  if inside : j<state.layout.nodes then (state.nodeOwner.view ⟨j,inside⟩).val else 0

theorem storeOwner_word {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (id : Fin slots) (j : ℕ) :
    ownerWord (state.withNodeOwners (state.nodeOwner.write node id).val
      (SFMHandleColumn.write_span _ _ _)) j=
      if node.val=j then id.val else ownerWord state j := by
  by_cases inside : j<state.layout.nodes
  · simp only [ownerWord,withNodeOwners,dif_pos inside]
    by_cases same : node.val=j
    · have eq : node=⟨j,inside⟩ := Fin.ext same
      rw [eq,SFMHandleColumn.write_same]
      simp only [Fin.val_mk,ite_true]
    · have eq : node≠⟨j,inside⟩ := fun he=>same (congrArg Fin.val he)
      rw [SFMHandleColumn.write_other _ _ _ _ eq,if_neg same]
  · have different : node.val≠j := by intro he;have h:=node.isLt;omega
    simp only [ownerWord,withNodeOwners,dif_neg inside,if_neg different]

end RegisterDyadicState
end SSSP.Primitives
