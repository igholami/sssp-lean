import SSSP.Routing.RetainedRoutingUFUnion

/-! Fieldwise erased refinements of the actual scalar merge. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

theorem merge_comp {reference : SmallLargeUF r}
    (state : RetainedRoutingUF r reference live) (small big : Fin r) (smallSize bigSize : ℕ)
    (size : smallSize=(reference.members small).length) (x : Fin r) :
    ((ofState state).merge small big smallSize bigSize).val.comp.cells[x.val]'(by
      rw [((ofState state).merge small big smallSize bigSize).val.comp.size_eq];exact x.isLt)=
      if x∈reference.members small then big else reference.comp x :=by
  subst smallSize
  let head:=readRetainedScalar state.heads state.headsOwned small
  have first : ∀v rest,reference.members small=v::rest → v=head.val :=by
    intro v rest eq
    have source:=state.head_eq small
    rw [eq] at source
    simp only [List.head?_cons,List.length_cons,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      ↓reduceIte,Option.some.injEq] at source
    dsimp only [head]
    rw [readRetainedScalar_val]
    exact source
  have correct:=relabelRoutingChain_correct state.next state.nextOwned (reference.members small)
    head.val big state.comp state.compOwned (ofState state).next_comp_disjoint first (state.links small) x
  unfold merge
  change (relabelRoutingChain state.next state.nextOwned (reference.members small).length
    head.val big state.comp state.compOwned (ofState state).next_comp_disjoint).val.val.cells[x.val]'_=_
  exact correct.trans (by split_ifs <;> simp only [state.comp_eq])

theorem merge_sizes (state : RoutingUFColumns capacity r live) (small big : Fin r)
    (smallSize bigSize : ℕ) (x : Fin r) :
    (state.merge small big smallSize bigSize).val.sizes.cells[x.val]'(by
      rw [(state.merge small big smallSize bigSize).val.sizes.size_eq];exact x.isLt)=
      if small=x then 0 else if big=x then smallSize+bigSize else
        state.sizes.cells[x.val]'(by rw [state.sizes.size_eq];exact x.isLt) :=by
  unfold merge
  simp only [writeRetainedScalar_at,Comp.emit_val]

theorem merge_heads (state : RoutingUFColumns capacity r live) (small big : Fin r)
    (smallSize bigSize : ℕ) (x : Fin r) :
    (state.merge small big smallSize bigSize).val.heads.cells[x.val]'(by
      rw [(state.merge small big smallSize bigSize).val.heads.size_eq];exact x.isLt)=
      if big=x then state.heads.cells[small.val]'(by rw [state.heads.size_eq];exact small.isLt) else
        state.heads.cells[x.val]'(by rw [state.heads.size_eq];exact x.isLt) :=by
  unfold merge
  simp only [writeRetainedScalar_at,readRetainedScalar_val]

theorem merge_next (state : RoutingUFColumns capacity r live) (small big : Fin r)
    (smallSize bigSize : ℕ) (x : Fin r) :
    (state.merge small big smallSize bigSize).val.next.cells[x.val]'(by
      rw [(state.merge small big smallSize bigSize).val.next.size_eq];exact x.isLt)=
      if state.tails.cells[small.val]'(by rw [state.tails.size_eq];exact small.isLt)=x then
        state.heads.cells[big.val]'(by rw [state.heads.size_eq];exact big.isLt) else
        state.next.cells[x.val]'(by rw [state.next.size_eq];exact x.isLt) :=by
  unfold merge
  simp only [writeRetainedScalar_at,readRetainedScalar_val]


theorem merge_tails (state : RoutingUFColumns capacity r live) (small big : Fin r)
    (smallSize bigSize : ℕ) : (state.merge small big smallSize bigSize).val.tails=state.tails :=rfl

theorem merge_count (state : RoutingUFColumns capacity r live) (small big : Fin r)
    (smallSize bigSize : ℕ) : (state.merge small big smallSize bigSize).val.numComps=state.numComps-1 :=rfl

end RoutingUFColumns
end SSSP.Routing
