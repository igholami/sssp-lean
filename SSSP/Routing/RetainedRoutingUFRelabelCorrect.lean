import SSSP.Routing.RetainedRoutingUFRelabel

/-! The actual next-pointer loop realizes smaller-component relabeling.
Membership in the reference list occurs only in the erased postcondition. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem relabelRoutingChain_correct {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (next : RetainedScalarArray capacity (Fin r) r) (nextOwned : ScalarArrayOwnership live next)
    (nodes : List (Fin r)) (vertex target : Fin r)
    (comp : RetainedScalarArray capacity (Fin r) r) (compOwned : ScalarArrayOwnership live comp)
    (apart : next.span.Disjoint comp.span)
    (first : ∀v rest,nodes=v::rest → v=vertex) (links : RoutingUFLinks next nodes) (x : Fin r) :
    let result:=(relabelRoutingChain next nextOwned nodes.length vertex target comp compOwned apart).val.val
    result.cells[x.val]'(by rw [result.size_eq];exact x.isLt)=
      if x∈nodes then target else comp.cells[x.val]'(by rw [comp.size_eq];exact x.isLt) :=by
  induction nodes generalizing vertex comp with
  | nil=>
    rw [relabelRoutingChain]
    simp only [List.length_nil,Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,
      List.not_mem_nil,↓reduceIte]
  | cons v rest ih=>
    have atHead:=first v rest rfl
    subst vertex
    let nextVertex:=readRetainedScalar next nextOwned v
    let written:=writeRetainedScalar comp compOwned v target
    have nextFirst : ∀w ws,rest=w::ws → w=nextVertex.val :=by
      intro w ws same
      subst rest
      have follows : next.cells[v.val]'(by rw [next.size_eq];exact v.isLt)=w :=links.1
      exact ((readRetainedScalar_val _ _ _).trans follows).symm
    have nextLinks : RoutingUFLinks next rest :=by
      cases rest with
      | nil=>trivial
      | cons w ws=>exact links.2
    have tail:=ih nextVertex.val written.val (writeRetainedScalar_owned _ _ _ _)
      (by rw [writeRetainedScalar_span];exact apart) nextFirst nextLinks
    rw [relabelRoutingChain]
    simp only [List.length_cons,Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel]
    rw [tail]
    simp only [List.mem_cons]
    by_cases inRest : x∈rest
    · simp only [inRest,or_true,↓reduceIte]
    · simp only [inRest,or_false,↓reduceIte]
      change (writeRetainedScalar comp compOwned v target).val.cells[x.val]'_=_
      simp only [writeRetainedScalar_cells,Array.getElem_set]
      by_cases same : x=v
      · have indexEq : v.val=x.val :=congrArg Fin.val same.symm
        simp only [same,indexEq,↓reduceIte]
      · have indexNe : v.val≠x.val :=fun equal=>same (Fin.ext equal.symm)
        simp only [same,indexNe,Ne.symm indexNe,↓reduceIte]

end SSSP.Routing
