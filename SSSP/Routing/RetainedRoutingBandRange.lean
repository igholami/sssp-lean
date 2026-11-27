import SSSP.Routing.RetainedRoutingBandsRefinement
import SSSP.Routing.RetainedRoutingBandRead

/-! Ordinary range analysis of assigned band words, independent of sortedness
or positivity assumptions used by the paper's geometric coverage lemmas. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RoutingBandReferenceValid (reference : RoutingBandReference) : Prop where
  classes : ∀index∈reference.classesRev,index<reference.anchorsRev.length
  current : match reference.current with
    | none=>True
    | some (index,_)=>index<reference.anchorsRev.length

 theorem routingBandReferenceReset_valid (reference : RoutingBandReference) (valid : RoutingBandReferenceValid reference)
    (exponent : ℕ) (weight : ℝ) : RoutingBandReferenceValid (routingBandReferenceReset exponent weight reference) :=by
  refine ⟨?_,?_⟩
  · intro index member
    change index∈reference.anchorsRev.length::reference.classesRev at member
    change index<(weight::reference.anchorsRev).length
    rcases List.mem_cons.mp member with same|old
    · subst index
      simp only [List.length_cons]
      omega
    · have bound:=valid.classes index old
      simp only [List.length_cons]
      omega
  · change reference.anchorsRev.length<(weight::reference.anchorsRev).length
    simp only [List.length_cons]
    omega

 theorem routingBandReferenceStep_valid (reference : RoutingBandReference) (valid : RoutingBandReferenceValid reference)
    (exponent : ℕ) (weight : ℝ) : RoutingBandReferenceValid (routingBandReferenceStep exponent weight reference) :=by
  cases current : reference.current with
  | none=>simpa only [routingBandReferenceStep,current] using routingBandReferenceReset_valid reference valid exponent weight
  | some pair=>
    rcases pair with ⟨index,upper⟩
    by_cases fits : weight<upper
    · simp only [routingBandReferenceStep,current,fits,↓reduceIte]
      refine ⟨?_,?_⟩
      · intro i member
        rcases List.mem_cons.mp member with same|old
        · subst i
          simpa only [current] using valid.current
        · exact valid.classes i old
      · simpa only [current] using valid.current
    · simpa only [routingBandReferenceStep,current,fits,↓reduceIte] using routingBandReferenceReset_valid reference valid exponent weight

 theorem routingBandReferencePass_valid {n : ℕ} (readWeight : Fin n→Comp ℝ) (exponent : ℕ)
    (fuel cursor : ℕ) (bounds : cursor+fuel≤n) (reference : RoutingBandReference)
    (valid : RoutingBandReferenceValid reference) :
    RoutingBandReferenceValid (routingBandReferencePass readWeight exponent fuel cursor bounds reference) :=by
  induction fuel generalizing cursor reference with
  | zero=>exact valid
  | succ fuel ih=>exact ih _ _ _ (routingBandReferenceStep_valid reference valid _ _)

 theorem routingBandRefines_class_bound {capacity n processed : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingBandColumns capacity n processed live) (reference : RoutingBandReference)
    (refines : RoutingBandRefines state reference) (valid : RoutingBandReferenceValid reference)
    (i : Fin n) (processedBound : i.val<processed) :
    state.assigned.cells[i.val]'(by rw [state.assigned.size_eq];exact i.isLt)<state.used :=by
  have lengthBound : i.val<(state.assigned.cells.toList.take processed).length :=by
    simp only [List.length_take,Array.length_toList,state.assigned.size_eq]
    exact Nat.lt_min.mpr ⟨processedBound,i.isLt⟩
  have member:=List.getElem_mem lengthBound
  simp only [List.getElem_take,Array.getElem_toList] at member
  have membership : state.assigned.cells[i.val]'(by rw [state.assigned.size_eq];exact i.isLt)∈
      state.assigned.cells.toList.take processed :=member
  have memberRef : state.assigned.cells[i.val]'(by rw [state.assigned.size_eq];exact i.isLt)∈reference.classesRev :=by
    simpa only [refines.classes_eq,List.mem_reverse] using membership
  rw [refines.used_eq]
  exact valid.classes _ memberRef

end SSSP.Routing
