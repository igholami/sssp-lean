import SSSP.Local.RetainedOwnerMarkCountSemantics
import SSSP.Local.RetainedOwnerResidualStepSemantics

/-! The fallback guard is exactly emptiness of the retained mark column. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem boolSum_zero (flags : List Bool) :
    (flags.map fun flag=>if flag then (1:ℕ) else 0).sum=0 ↔∀flag∈flags,flag=false :=by
  induction flags with
  | nil=>simp
  | cons flag flags ih=>cases flag <;> simp [ih]

 theorem countMarked_zero_iff (input : RetainedMSTSelectionInput G T root capacity live)
    (state : State input) :
    (countMarked input state G.n 0 (by rw [input.graph.nWord_eq])).val=0 ↔
      ∀v : Fin G.n,state.markedValue v=false :=by
  rw [countMarked_val]
  simp only [Nat.zero_add]
  rw [List.take_of_length_le (by simp only [Array.length_toList,state.marked.size_eq];exact le_rfl)]
  rw [boolSum_zero]
  constructor
  · intro all v
    have member : state.markedValue v∈state.marked.cells.toList :=by
      have h:=List.getElem_mem (l:=state.marked.cells.toList) (n:=v.val)
        (by simpa only [Array.length_toList,state.marked.size_eq] using v.isLt)
      simpa only [Array.getElem_toList] using h
    exact all _ member
  · intro all flag member
    obtain ⟨i,hi,same⟩:=List.mem_iff_getElem.mp member
    have bound : i<G.n :=by simpa only [Array.length_toList,state.marked.size_eq] using hi
    have value:=all ⟨i,bound⟩
    have hs : state.markedValue ⟨i,bound⟩=flag :=by
      simpa only [State.markedValue,Array.getElem_toList] using same
    exact hs.symm.trans value

end SSSP.Local.RetainedOwnerResidual
