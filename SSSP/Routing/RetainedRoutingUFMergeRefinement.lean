import SSSP.Routing.RetainedRoutingUFUnionFields
import SSSP.Routing.RetainedRoutingUFLinks

/-! The scalar merge realizes the existing smaller-to-larger member-list
semantics. Every list operation in this module is erased proof data. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingMergedReference {r : ℕ} (reference : SmallLargeUF r) (small big : Fin r) : SmallLargeUF r where
  comp:=fun v=>if v∈reference.members small then big else reference.comp v
  members:=fun c=>if c=small then [] else if c=big then reference.members small++reference.members big else reference.members c
  numComps:=reference.numComps-1

namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

/-- Package only the actual returned columns, with erased refinement evidence. -/
noncomputable def certifyMerge {reference : SmallLargeUF r} {E : Finset (Sym2 (Fin r))}
    (state : RetainedRoutingUF r reference live) (inv : SLInv E reference)
    (small big : Fin r) (distinct : small≠big) (smallActive : reference.comp small=small)
    (bigActive : reference.comp big=big) (smallSize bigSize : ℕ)
    (smallSize_eq : smallSize=(reference.members small).length)
    (bigSize_eq : bigSize=(reference.members big).length) :
    RetainedRoutingUF r (routingMergedReference reference small big) live :=by
  let current:=((ofState state).merge small big smallSize bigSize).val
  let tail:=state.tails.cells[small.val]'(by rw [state.tails.size_eq];exact small.isLt)
  let head:=state.heads.cells[big.val]'(by rw [state.heads.size_eq];exact big.isLt)
  have smallMem : small∈reference.members small :=(inv.mem_iff small small).mpr smallActive
  have bigMem : big∈reference.members big :=(inv.mem_iff big big).mpr bigActive
  have smallNonempty : reference.members small≠[] :=List.ne_nil_of_mem smallMem
  have bigNonempty : reference.members big≠[] :=List.ne_nil_of_mem bigMem
  have smallPositive : (reference.members small).length≠0 :=fun zero=>smallNonempty (List.eq_nil_of_length_eq_zero zero)
  have bigPositive : (reference.members big).length≠0 :=fun zero=>bigNonempty (List.eq_nil_of_length_eq_zero zero)
  have last : (reference.members small).getLast?=some tail :=by
    exact (state.tail_eq small).trans (if_neg smallPositive)
  have first : (reference.members big).head?=some head :=by
    exact (state.head_eq big).trans (if_neg bigPositive)
  have tailMem : tail∈reference.members small :=List.mem_of_mem_getLast? (by rw [last];simp)
  have outside (c : Fin r) (ne : c≠small) : tail∉reference.members c :=by
    intro member
    have a:=(inv.mem_iff small tail).mp tailMem
    have b:=(inv.mem_iff c tail).mp member
    exact ne (b.symm.trans a)
  have next_eq : current.next=(writeRetainedScalar state.next state.nextOwned tail head).val :=by
    simp only [current,merge,ofState,readRetainedScalar_val,tail,head]
  refine {
    comp:=current.comp,next:=current.next,sizes:=current.sizes,heads:=current.heads,tails:=current.tails
    compOwned:=current.compOwned,nextOwned:=current.nextOwned,sizesOwned:=current.sizesOwned
    headsOwned:=current.headsOwned,tailsOwned:=current.tailsOwned,separate:=current.separate
    numComps:=current.numComps
    numComps_eq:=?_
    comp_eq:=?_
    size_eq:=?_
    head_eq:=?_
    tail_eq:=?_
    links:=?_ }
  · change state.numComps-1=reference.numComps-1
    rw [state.numComps_eq]
  · intro x
    exact merge_comp state small big smallSize bigSize smallSize_eq x
  · intro x
    have field:=merge_sizes (ofState state) small big smallSize bigSize x
    change current.sizes.cells[x.val]'_= _ at field
    rw [field]
    by_cases xs : x=small
    · subst x
      simp [routingMergedReference]
    · by_cases xb : x=big
      · subst x
        simp [routingMergedReference,distinct,Ne.symm distinct,smallSize_eq,bigSize_eq]
      · simp only [Ne.symm xs,Ne.symm xb,↓reduceIte,routingMergedReference,xs,xb]
        exact state.size_eq x
  · intro x
    have field:=merge_heads (ofState state) small big smallSize bigSize x
    change current.heads.cells[x.val]'_= _ at field
    rw [field]
    by_cases xs : x=small
    · subst x
      simp [routingMergedReference]
    · by_cases xb : x=big
      · subst x
        simp only [routingMergedReference,Ne.symm distinct,↓reduceIte,List.length_append]
        rw [List.head?_append_of_ne_nil _ smallNonempty]
        have source:=state.head_eq small
        rw [if_neg smallPositive] at source
        rw [source,if_neg (by omega : (reference.members small).length+(reference.members big).length≠0)]
        rfl
      · simp only [routingMergedReference,xs,xb,Ne.symm xb,↓reduceIte]
        exact state.head_eq x
  · intro x
    change ((routingMergedReference reference small big).members x).getLast? = _
    by_cases xs : x=small
    · subst x
      simp [routingMergedReference]
    · by_cases xb : x=big
      · subst x
        simp only [routingMergedReference,Ne.symm distinct,↓reduceIte,List.length_append]
        rw [List.getLast?_append_of_ne_nil _ bigNonempty]
        have source:=state.tail_eq big
        rw [if_neg bigPositive] at source
        rw [source,if_neg (by omega : (reference.members small).length+(reference.members big).length≠0)]
        rfl
      · simp only [routingMergedReference,xs,xb,↓reduceIte]
        exact state.tail_eq x
  · intro c
    rw [next_eq]
    by_cases cs : c=small
    · subst c
      simp only [routingMergedReference,↓reduceIte,RoutingUFLinks]
    · by_cases cb : c=big
      · subst c
        simp only [routingMergedReference,Ne.symm distinct,↓reduceIte]
        exact routingUFLinks_splice state.next state.nextOwned _ _ tail head
          (inv.members_nodup small) last first (outside big (Ne.symm distinct))
          (state.links small) (state.links big)
      · simp only [routingMergedReference,cs,cb,↓reduceIte]
        exact routingUFLinks_write_frame state.next state.nextOwned tail head _ (outside c cs) (state.links c)

 theorem certifyMerge_columns {reference : SmallLargeUF r} {E : Finset (Sym2 (Fin r))}
    (state : RetainedRoutingUF r reference live) (inv : SLInv E reference)
    (small big : Fin r) (distinct : small≠big) (smallActive : reference.comp small=small)
    (bigActive : reference.comp big=big) (smallSize bigSize : ℕ)
    (smallSize_eq : smallSize=(reference.members small).length)
    (bigSize_eq : bigSize=(reference.members big).length) :
    ofState (certifyMerge state inv small big distinct smallActive bigActive smallSize bigSize
      smallSize_eq bigSize_eq)=((ofState state).merge small big smallSize bigSize).val :=rfl

end RoutingUFColumns
end SSSP.Routing
