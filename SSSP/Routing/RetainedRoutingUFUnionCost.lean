import SSSP.Routing.RetainedRoutingUFUnion

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

theorem merge_cost (state : RoutingUFColumns capacity r live)
    (small big : Fin r) (smallSize bigSize : ℕ) :
    (state.merge small big smallSize bigSize).cost≤12*smallSize+34 :=by
  have tail:=relabelRoutingChain_cost state.next state.nextOwned smallSize
    (readRetainedScalar state.heads state.headsOwned small).val big state.comp state.compOwned
    state.next_comp_disjoint
  unfold merge
  simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
    Comp.emit,readRetainedScalar,writeRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left]
  simp only [Comp.cost,readRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left] at tail
  omega

/-- The exact small-component size in the bound is a denotation of the two
actual size reads; no list traversal is used to select or execute the merge. -/
theorem unite_cost (state : RoutingUFColumns capacity r live) (u v : Fin r) :
    let a:=(readRetainedScalar state.sizes state.sizesOwned
      (readRetainedScalar state.comp state.compOwned u).val).val
    let b:=(readRetainedScalar state.sizes state.sizesOwned
      (readRetainedScalar state.comp state.compOwned v).val).val
    (state.unite u v).cost≤12*min a b+55 :=by
  dsimp only
  unfold unite
  dsimp only
  split_ifs with equal small
  · simp only [Comp.cost,List.length_append,Comp.pure,Comp.wordEq,Comp.emit,
      readRetainedScalar,List.length_cons,List.length_nil]
    omega
  · have mergeBound:=merge_cost state
      (readRetainedScalar state.comp state.compOwned u).val
      (readRetainedScalar state.comp state.compOwned v).val
      (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned u).val).val
      (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned v).val).val
    have sizesLe : (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned u).val).val≤
        (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned v).val).val :=by
      simpa only [Comp.emit_val,Comp.wordLe_val,decide_eq_true_eq] using small
    rw [Nat.min_eq_left sizesLe]
    simp only [Comp.cost,readRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left] at mergeBound
    simp only [Comp.cost,List.length_append,Comp.invoke_trace,Comp.wordEq,Comp.wordLe,
      Comp.emit,readRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left,List.length_cons,List.length_nil]
    omega
  · have mergeBound:=merge_cost state
      (readRetainedScalar state.comp state.compOwned v).val
      (readRetainedScalar state.comp state.compOwned u).val
      (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned v).val).val
      (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned u).val).val
    have sizesLe : (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned v).val).val≤
        (readRetainedScalar state.sizes state.sizesOwned
        (readRetainedScalar state.comp state.compOwned u).val).val :=by
      have notLe : ¬(readRetainedScalar state.sizes state.sizesOwned
          (readRetainedScalar state.comp state.compOwned u).val).val≤
          (readRetainedScalar state.sizes state.sizesOwned
          (readRetainedScalar state.comp state.compOwned v).val).val :=by
        simpa only [Comp.emit_val,Comp.wordLe_val,decide_eq_true_eq] using small
      omega
    rw [Nat.min_eq_right sizesLe]
    simp only [Comp.cost,readRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left] at mergeBound
    simp only [Comp.cost,List.length_append,Comp.invoke_trace,Comp.wordEq,Comp.wordLe,
      Comp.emit,readRetainedScalar,Comp.emit_val,Nat.add_sub_cancel_left,List.length_cons,List.length_nil]
    omega

/-- The concrete column operation is within a fixed factor of the existing
smaller-to-larger reference charge, so its potential analysis can be reused
once the scalar state-refinement invariant has been established. -/
theorem unite_cost_reference {reference : SmallLargeUF r}
    (state : RetainedRoutingUF r reference live) (u v : Fin r) :
    ((ofState state).unite u v).cost≤8*(slUnion reference u v).cost :=by
  have bound:=unite_cost (ofState state) u v
  simp only [ofState,readRetainedScalar_val,state.comp_eq,state.size_eq] at bound
  change ((ofState state).unite u v).cost≤_ at bound
  by_cases equal : reference.comp u=reference.comp v
  · have actual : ((ofState state).unite u v).cost=10 :=by
      simp [unite,ofState,readRetainedScalar,Comp.wordEq,Comp.emit,state.comp_eq,equal,
        Comp.cost,Nat.add_sub_cancel_left]

    rw [actual]
    simp [slUnion,equal,Comp.bind_cost']
  · have old : (slUnion reference u v).cost=
        2*min (reference.members (reference.comp u)).length
          (reference.members (reference.comp v)).length+7 :=by
      by_cases le : (reference.members (reference.comp u)).length≤
          (reference.members (reference.comp v)).length
      · simp [slUnion,equal,le,Comp.bind_cost',relabelList_cost,Nat.min_eq_left le]
        <;> omega
      · simp [slUnion,equal,le,Comp.bind_cost',relabelList_cost,Nat.min_eq_right (by omega :
          (reference.members (reference.comp v)).length≤(reference.members (reference.comp u)).length)]
        <;> omega
    rw [old]
    omega

end RoutingUFColumns
end SSSP.Routing
