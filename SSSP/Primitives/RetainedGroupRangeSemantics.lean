import SSSP.Primitives.RetainedGroupKeyScan

/-! Coverage, unique interval lookup, and key homogeneity derived from the
actual retained boundary columns. All witness search below is proof-only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
namespace GroupRangePartition
variable {capacity n count : ℕ} {live : List (ScalarSpan capacity)}
    {columns : GroupBoundaryColumns capacity n live}

theorem start_mono (partition : GroupRangePartition columns count) (i j : Fin n)
    (used : j.val<count) (ordered : i.val≤j.val) : columns.lo i≤columns.lo j :=by
  have chain : ∀b,i.val≤b→(bound : b<count)→
      columns.lo i≤columns.lo ⟨b,by have:=partition.count_le;omega⟩ :=by
    intro b lower
    induction b,lower using Nat.le_induction with
    | base=>intro bound;exact le_rfl
    | succ b lower ih=>
      intro bound
      have previous : b<count :=by omega
      have step:=partition.valid ⟨b,by have:=partition.count_le;omega⟩ previous
      have linked:=partition.adjacent ⟨b,by have:=partition.count_le;omega⟩ bound
      exact (ih previous).trans (step.1.trans_eq linked)
  exact chain j.val ordered used

theorem separated (partition : GroupRangePartition columns count) (i j : Fin n)
    (used : j.val<count) (ordered : i.val<j.val) : columns.hi i≤columns.lo j :=by
  have adjacent:=partition.adjacent i (show i.val+1<count by omega)
  have mono:=partition.start_mono ⟨i.val+1,by have:=partition.count_le;omega⟩ j used
    (show i.val+1≤j.val by omega)
  exact adjacent.trans_le mono

theorem unique (partition : GroupRangePartition columns count) (position : ℕ)
    (i j : Fin n) (iu : i.val<count) (ju : j.val<count)
    (il : columns.lo i≤position) (ir : position<columns.hi i)
    (jl : columns.lo j≤position) (jr : position<columns.hi j) : i=j :=by
  by_contra different
  have ne:=Fin.val_ne_of_ne different
  rcases lt_or_gt_of_ne ne with less|greater
  · have apart:=partition.separated i j ju less
    omega
  · have apart:=partition.separated j i iu greater
    omega

theorem covers (partition : GroupRangePartition columns count) (position : ℕ) (inside : position<n) :
    ∃i : Fin n,i.val<count ∧ columns.lo i≤position ∧ position<columns.hi i :=by
  have positive : 0<count :=by by_contra not;have empty:=partition.empty (by omega);omega
  let last : Fin n:=⟨count-1,by have:=partition.count_le;omega⟩
  have lastEnd : columns.hi last=n :=partition.last last (by dsimp only [last];omega)
  let P : ℕ→Prop:=fun value=>∃i : Fin n,i.val=value ∧ value<count ∧ position<columns.hi i
  have existsEnd : ∃value,P value :=⟨last.val,last,rfl,by dsimp only [last];omega,by rw [lastEnd];exact inside⟩
  obtain ⟨i,equal,used,right⟩:=Nat.find_spec existsEnd
  refine ⟨i,by omega,?_,right⟩
  by_cases zero : i.val=0
  · have same : columns.lo i=0 :=by
      have first:=partition.first positive
      simpa only [GroupBoundaryColumns.lo,zero] using first
    omega
  · let previous : Fin n:=⟨i.val-1,by have:=i.isLt;omega⟩
    have previousUsed : previous.val<count :=by dsimp only [previous];omega
    have previousEnd : columns.hi previous≤position :=by
      by_contra not
      have earlier : previous.val<Nat.find existsEnd :=by dsimp only [previous];omega
      exact Nat.find_min existsEnd earlier ⟨previous,rfl,previousUsed,by omega⟩
    have linked:=partition.adjacent previous (by dsimp only [previous];omega)
    have nextIndex : (⟨previous.val+1,by have:=partition.count_le;dsimp only [previous];omega⟩ : Fin n)=i :=
      Fin.ext (by dsimp only [previous];omega)
    change columns.hi previous=columns.lo ⟨previous.val+1,by have:=partition.count_le;dsimp only [previous];omega⟩ at linked
    rw [nextIndex] at linked
    omega

theorem homogeneous {α : Type} (partition : GroupRangePartition columns count)
    (key : ℕ→α) (boundaries : CompletedGroupKeyBoundaries columns count key)
    (group : Fin n) (used : group.val<count) :
    ∀position,columns.lo group≤position→position<columns.hi group→
      key position=key (columns.lo group) :=by
  have aux : ∀position,columns.lo group≤position→position<columns.hi group→
      key position=key (columns.lo group) :=by
    intro position lower
    induction position,lower using Nat.le_induction with
    | base=>intro upper;rfl
    | succ position lower ih=>
      intro upper
      have oldUpper : position<columns.hi group :=by omega
      have prior:=ih oldUpper
      have within:=partition.valid group used
      change columns.lo group≤columns.hi group ∧ columns.hi group≤n at within
      have unchanged : key position=key (position+1) :=by
        by_contra different
        have changeAt : key ((position+1)-1)≠key (position+1) :=by simpa only [Nat.add_sub_cancel] using different
        obtain ⟨other,otherUsed,startEq⟩:=
          (boundaries (position+1) (by omega) (by omega)).mp changeAt
        by_cases same : other=group
        · subst other
          omega
        · have unequal:=Fin.val_ne_of_ne same
          rcases lt_or_gt_of_ne unequal with earlier|later
          · have apart:=partition.separated other group used earlier
            have validOther:=partition.valid other otherUsed
            change columns.lo other≤columns.hi other ∧ columns.hi other≤n at validOther
            omega
          · have apart:=partition.separated group other otherUsed later
            omega
      exact unchanged.symm.trans prior
  exact aux
theorem same_group_of_equal {α : Type} (partition : GroupRangePartition columns count)
    (key : ℕ→α) (boundaries : CompletedGroupKeyBoundaries columns count key)
    (between_equal : ∀a b c,a≤b→b≤c→c<n→key a=key c→key a=key b)
    (x y : ℕ) (xy : x≤y) (yn : y<n) (equal : key x=key y)
    (i j : Fin n) (iu : i.val<count) (ju : j.val<count)
    (il : columns.lo i≤x) (ir : x<columns.hi i)
    (jl : columns.lo j≤y) (jr : y<columns.hi j) : i=j :=by
  by_contra different
  have ne:=Fin.val_ne_of_ne different
  have earlier : i.val<j.val :=by
    by_contra not
    have later : j.val < i.val :=by omega
    have apart:=partition.separated j i iu later
    omega
  have nextUsed : i.val+1<count :=by omega
  let next : Fin n:=⟨i.val+1,by have:=partition.count_le;omega⟩
  have linked : columns.hi i=columns.lo next :=partition.adjacent i nextUsed
  have nextBefore : columns.lo next≤columns.lo j :=
    partition.start_mono next j ju (by change i.val+1≤j.val;omega)
  have positive : 0<columns.hi i :=by omega
  have before : columns.hi i<n :=by omega
  have changeAt : key (columns.hi i-1)≠key (columns.hi i) :=
    (boundaries (columns.hi i) positive before).mpr ⟨next,nextUsed,linked.symm⟩
  have atBoundary:=between_equal x (columns.hi i) y (by omega) (by omega) yn equal
  have preceding:=between_equal x (columns.hi i-1) y (by omega) (by omega) yn equal
  exact changeAt (preceding.symm.trans atBoundary)

theorem maximal_boundary {α : Type} (partition : GroupRangePartition columns count)
    (key : ℕ→α) (boundaries : CompletedGroupKeyBoundaries columns count key)
    (strict : ∀i : Fin n,i.val<count→columns.lo i<columns.hi i)
    (group : Fin n) (nextUsed : group.val+1<count) :
    key (columns.hi group-1)≠key (columns.hi group) :=by
  let next : Fin n:=⟨group.val+1,by have:=partition.count_le;omega⟩
  have used : group.val<count :=by omega
  have linked : columns.hi group=columns.lo next :=partition.adjacent group nextUsed
  have positive : 0<columns.hi group :=by have h:=strict group used;omega
  have nextStrict:=strict next nextUsed
  have nextValid:=partition.valid next nextUsed
  change columns.lo next≤columns.hi next ∧ columns.hi next≤n at nextValid
  have before : columns.hi group<n :=by omega
  exact (boundaries _ positive before).mpr ⟨next,nextUsed,linked.symm⟩

end GroupRangePartition
end SSSP.Primitives
