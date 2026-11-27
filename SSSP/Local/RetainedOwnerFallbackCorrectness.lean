import SSSP.Local.RetainedOwnerRawMarks
import SSSP.Local.RetainedOwnerRawMarkCorrectness
import SSSP.Local.RetainedOwnerEmptyMarks

/-! The actual counted fallback produces exactly the paper's initial
nonempty separator set A₀. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem finishRawMarks_correct
    (input : RetainedMSTSelectionInput G.toMultigraph T G.defaultRoot capacity live)
    (blockWord : ℕ) (initial : State input)
    (pending : ∀v,initial.pendingValue v=1) (marked : ∀v,initial.markedValue v=false) (v : Fin G.n) :
    (finishRawMarks input blockWord initial).val.markedValue v=true ↔v∈markSetA0 G T blockWord :=by
  classical
  let swept:=(run input blockWord G.n (by rw [input.graph.nWord_eq]) initial).val
  have correct : ∀u,swept.markedValue u=(rootedOfTree T G.defaultRoot).isPostMark blockWord u :=
    run_marked_correct input blockWord initial pending marked
  by_cases occupied : (rawMarks G T blockWord).Nonempty
  · have nonzero : (countMarked input swept G.n 0 (by rw [input.graph.nWord_eq])).val≠0 :=by
      intro zero
      have absent:=(countMarked_zero_iff input swept).mp zero
      obtain ⟨u,member⟩:=occupied
      have yes : (rootedOfTree T G.defaultRoot).isPostMark blockWord u=true :=(Finset.mem_filter.mp member).2
      have no:=(correct u).symm.trans (absent u)
      simp only [yes,Bool.true_eq_false] at no
    dsimp only [swept] at nonzero
    unfold finishRawMarks
    simp only [Comp.bindCertified_val,ReadonlyGraphInput.readNodeCount_val,Comp.bind_val',
      Comp.invoke_val,Comp.emit_val,Nat.zero_add,Comp.wordZeroGuard_val]
    simp only [nonzero,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_val]
    rw [correct v]
    rw [markSetA0,if_pos occupied]
    simp only [rawMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  · have absent : ∀u,swept.markedValue u=false :=by
      intro u
      rw [correct u]
      cases markEq : (rootedOfTree T G.defaultRoot).isPostMark blockWord u with
      | false=>rfl
      | true=>
          exact False.elim (occupied ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,markEq⟩⟩)
    have zero:=(countMarked_zero_iff input swept).mpr absent
    dsimp only [swept] at zero absent
    unfold finishRawMarks
    simp only [Comp.bindCertified_val,ReadonlyGraphInput.readNodeCount_val,Comp.bind_val',
      Comp.invoke_val,Comp.emit_val,Nat.zero_add,Comp.wordZeroGuard_val]
    simp only [zero,decide_true,↓reduceIte,Comp.bind_val',Comp.invoke_val,Comp.emit_val]
    rw [State.setMarked_value,input.rootWord_eq]
    simp only [absent v,markSetA0,occupied,↓reduceIte,Finset.mem_singleton]
    by_cases same : G.defaultRoot=v
    · subst v
      simp only [ite_true]
    · have reverse : v≠G.defaultRoot:=Ne.symm same
      simp only [same,reverse,↓reduceIte,Bool.false_eq_true]

end SSSP.Local.RetainedOwnerResidual
