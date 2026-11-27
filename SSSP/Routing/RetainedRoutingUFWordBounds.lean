import SSSP.Routing.RetainedRoutingUFUnionAnalysis

/-! Ordinary word-range analysis for the compressed routing UF. The bounds
follow from the actual state refinement and finite component partition. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingUF_member_length_le {r : ℕ} {reference : SmallLargeUF r}
    {E : Finset (Sym2 (Fin r))} (inv : SLInv E reference) (c : Fin r) :
    (reference.members c).length≤r :=by
  calc (reference.members c).length=(reference.members c).toFinset.card :=
        (List.toFinset_card_of_nodup (inv.members_nodup c)).symm
    _≤(Finset.univ : Finset (Fin r)).card :=Finset.card_le_card (Finset.subset_univ _)
    _=r :=by simp

 theorem routingUF_numComps_le {r : ℕ} {reference : SmallLargeUF r}
    {E : Finset (Sym2 (Fin r))} (inv : SLInv E reference) : reference.numComps≤r :=by
  rw [inv.numComps_eq]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

 theorem routingUF_numComps_ge_two {r : ℕ} {reference : SmallLargeUF r}
    {E : Finset (Sym2 (Fin r))} (inv : SLInv E reference) (u v : Fin r)
    (distinct : reference.comp u≠reference.comp v) : 2≤reference.numComps :=by
  have subset : ({reference.comp u,reference.comp v} : Finset (Fin r))⊆
      Finset.univ.filter (fun c=>reference.comp c=c) :=by
    intro c member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with member|member
    · subst c
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inv.comp_idem u⟩
    · subst c
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inv.comp_idem v⟩
  have card : ({reference.comp u,reference.comp v} : Finset (Fin r)).card=2 :=by simp [distinct]
  rw [inv.numComps_eq,←card]
  exact Finset.card_le_card subset

 theorem retainedRoutingUF_size_read_le {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    {reference : SmallLargeUF r} {E : Finset (Sym2 (Fin r))}
    (state : RetainedRoutingUF r reference live) (inv : SLInv E reference) (c : Fin r) :
    (state.readSize c).val≤r :=by
  rw [state.readSize_val]
  exact routingUF_member_length_le inv c

 theorem routingUF_merge_sum_le {r : ℕ} {reference : SmallLargeUF r}
    {E : Finset (Sym2 (Fin r))} (inv : SLInv E reference) (small big : Fin r) (distinct : small≠big) :
    (reference.members small).length+(reference.members big).length≤r :=by
  have disjoint : List.Disjoint (reference.members small) (reference.members big) :=by
    intro x ha hb
    exact distinct (((inv.mem_iff small x).mp ha).symm.trans ((inv.mem_iff big x).mp hb))
  have nodup := (inv.members_nodup small).append (inv.members_nodup big) disjoint
  calc (reference.members small).length+(reference.members big).length=
        (reference.members small++reference.members big).length :=(List.length_append ..).symm
    _=(reference.members small++reference.members big).toFinset.card :=(List.toFinset_card_of_nodup nodup).symm
    _≤(Finset.univ : Finset (Fin r)).card :=Finset.card_le_card (Finset.subset_univ _)
    _=r :=by simp

end SSSP.Routing
