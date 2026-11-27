import SSSP.Primitives.TreeQueriesCore

/-! The represented unmarked-component rows form a disjoint vertex partition. -/
set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

theorem unmarkedPreorder_mem_ancestor {k : ℕ} (F : RootedForest k) (B : ℕ)
    (u v : Fin (k+1)) (hu : isMarked F B u=false) (hv : v∈unmarkedPreorder F B u) :
    isMarked F B v=false ∧ F.augment.IsAncestor u v := by
  rw [unmarkedPreorder_eq] at hv
  rcases List.mem_cons.mp hv with rfl | hm
  · exact ⟨hu,F.augment.isAncestor_refl _⟩
  · obtain ⟨c,hc,hv⟩ := List.mem_flatMap.mp hm
    have hp := (mem_unmarkedChildren_iff F B u c).mp hc
    have ih := unmarkedPreorder_mem_ancestor F B c v hp.2 hv
    exact ⟨ih.1,F.augment.isAncestor_trans (F.augment.isAncestor_parent hp.1) ih.2⟩
termination_by (k+1)-F.augment.depth u
decreasing_by
  have hd:=F.augment.depth_parent c u hp.1
  have hl:=F.augment.depth_lt c
  omega

theorem unmarkedPreorder_nodup {k : ℕ} (F : RootedForest k) (B : ℕ)
    (u : Fin (k+1)) (hu : isMarked F B u=false) : (unmarkedPreorder F B u).Nodup := by
  rw [unmarkedPreorder_eq,List.nodup_cons]
  constructor
  · intro hm
    obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
    have hp := (mem_unmarkedChildren_iff F B u c).mp hc
    have ha := (unmarkedPreorder_mem_ancestor F B c u hp.2 hm).2
    have hd:=F.augment.depth_parent c u hp.1
    have hl:=ha.1
    omega
  · apply List.nodup_flatMap.mpr
    constructor
    · intro c hc
      exact unmarkedPreorder_nodup F B c ((mem_unmarkedChildren_iff F B u c).mp hc).2
    · have hn : (unmarkedChildren F B u).Nodup := (children_nodup F.augment u).filter _
      apply hn.imp_of_mem
      intro c d hc hd hne
      apply List.disjoint_left.mpr
      intro x hx hy
      have hcp := (mem_unmarkedChildren_iff F B u c).mp hc
      have hdp := (mem_unmarkedChildren_iff F B u d).mp hd
      have hcx := (unmarkedPreorder_mem_ancestor F B c x hcp.2 hx).2
      have hdx := (unmarkedPreorder_mem_ancestor F B d x hdp.2 hy).2
      have hcdepth:=F.augment.depth_parent c u hcp.1
      have hddepth:=F.augment.depth_parent d u hdp.1
      exact hne (F.augment.isAncestor_of_eq_depth hcx hdx (by omega))
termination_by (k+1)-F.augment.depth u
decreasing_by
  have hp := (mem_unmarkedChildren_iff F B u c).mp hc
  have hd:=F.augment.depth_parent c u hp.1
  have hl:=F.augment.depth_lt c
  omega

theorem componentTop_fixed {k : ℕ} (F : RootedForest k) (B : ℕ)
    (v : Fin (k+1)) (hv : isMarked F B v=false) :
    compTop F B (compTop F B v)=compTop F B v := by
  obtain ⟨p,hp,hm⟩ := (compTop_spec F B v hv).2.2.1
  conv_lhs => rw [compTop]
  split
  · rfl
  · rename_i q hq
    have he : q=p := Option.some.inj (hq.symm.trans hp)
    subst q
    exact if_pos hm

theorem unmarkedPreorder_compTop {k : ℕ} (F : RootedForest k) (B : ℕ)
    (u v : Fin (k+1)) (hu : isMarked F B u=false)
    (hv : v∈unmarkedPreorder F B u) : compTop F B v=compTop F B u := by
  rw [unmarkedPreorder_eq] at hv
  rcases List.mem_cons.mp hv with rfl | hm
  · rfl
  · obtain ⟨c,hc,hv⟩ := List.mem_flatMap.mp hm
    have hp := (mem_unmarkedChildren_iff F B u c).mp hc
    have htop : compTop F B c=compTop F B u := by
      conv_lhs => rw [compTop]
      split
      · rename_i he
        have hh := he.symm.trans hp.1
        cases hh
      · rename_i p he
        have he' : p=u := Option.some.inj (he.symm.trans hp.1)
        subst p
        simp only [hu,Bool.false_eq_true,ite_false]
    exact (unmarkedPreorder_compTop F B c v hp.2 hv).trans htop
termination_by (k+1)-F.augment.depth u
decreasing_by
  have hd:=F.augment.depth_parent c u hp.1
  have hl:=F.augment.depth_lt c
  omega

def unmarkedComponentTopSet {k : ℕ} (F : RootedForest k) (B : ℕ) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun u => isMarked F B u=false ∧ compTop F B u=u)

theorem sum_unmarkedComponentSizes_le {k : ℕ} (F : RootedForest k) (B : ℕ) :
    (∑ u ∈ unmarkedComponentTopSet F B,(unmarkedPreorder F B u).length)≤k+1 := by
  let roots := unmarkedComponentTopSet F B
  have hroot : ∀ u∈roots,isMarked F B u=false ∧ compTop F B u=u := by
    intro u hu
    exact (Finset.mem_filter.mp hu).2
  have hd : Set.PairwiseDisjoint (roots : Set (Fin (k+1)))
      (fun u => (unmarkedPreorder F B u).toFinset) := by
    intro u hu v hv hne
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx hy
    have hx' := unmarkedPreorder_compTop F B u x (hroot u hu).1 (List.mem_toFinset.mp hx)
    have hy' := unmarkedPreorder_compTop F B v x (hroot v hv).1 (List.mem_toFinset.mp hy)
    rw [(hroot u hu).2] at hx'
    rw [(hroot v hv).2] at hy'
    exact hne (hx'.symm.trans hy')
  have hcards : (∑ u∈roots,(unmarkedPreorder F B u).length)=
      (roots.biUnion (fun u => (unmarkedPreorder F B u).toFinset)).card := by
    rw [Finset.card_biUnion hd]
    apply Finset.sum_congr rfl
    intro u hu
    exact (List.toFinset_card_of_nodup (unmarkedPreorder_nodup F B u (hroot u hu).1)).symm
  change (∑ u∈roots,(unmarkedPreorder F B u).length)≤k+1
  rw [hcards]
  exact le_trans (Finset.card_le_univ _) (by simp)

end SSSP.Primitives
