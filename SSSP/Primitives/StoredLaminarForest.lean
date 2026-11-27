import SSSP.Primitives.StoredClusterSelection
import SSSP.Primitives.TreeQueries
import SSSP.Primitives.WordHalvingCount

/-! A polynomial implementation of laminar parent/depth/root construction
from explicit stored membership rows. It does not assert a paper-optimal bound.
Cardinalities, candidate lists, parent IDs and depth counts are computed; roots
are read through the implemented tree-query index of the resulting forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure StoredLaminarFamily (n : ℕ) where
  data : StoredClusterRows n
  nonempty : ∀u,(data.memberSet u).Nonempty
  injective : Function.Injective data.memberSet
  laminar : ∀u v,Disjoint (data.memberSet u) (data.memberSet v) ∨
    data.memberSet u⊆data.memberSet v ∨ data.memberSet v⊆data.memberSet u

namespace StoredLaminarFamily
variable {n : ℕ} (family : StoredLaminarFamily n)

noncomputable def supers (u : Fin family.data.size) : Finset (Fin family.data.size) :=
  Finset.univ.filter fun v => family.data.memberSet u⊂family.data.memberSet v

noncomputable def buildDepths : Comp (Fin family.data.size → ℕ) :=
  buildDependentTable fun u =>
    Comp.bind (collectClusterCandidates (family.data.testProperSubset u) (List.finRange family.data.size)) fun candidates =>
      countStoredList candidates

theorem buildDepths_val (u : Fin family.data.size) :
    family.buildDepths.val u=(family.supers u).card := by
  rw [buildDepths,buildDependentTable_val]
  simp only [Comp.bind_val',countStoredList_val,Nat.zero_add,collectClusterCandidates_val]
  have hnd := (List.nodup_finRange family.data.size).filter
    (fun v => (family.data.testProperSubset u v).val)
  rw [←List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,supers,
    Finset.mem_filter,Finset.mem_univ,true_and,family.data.testProperSubset_correct]

noncomputable def buildParents (cardinality : Fin family.data.size → ℕ) :
    Comp (Fin family.data.size → Option (Fin family.data.size)) :=
  buildDependentTable (family.data.selectParent cardinality)

theorem supers_total (u a b : Fin family.data.size)
    (ha : a∈family.supers u) (hb : b∈family.supers u) :
    family.data.memberSet a⊆family.data.memberSet b ∨ family.data.memberSet b⊆family.data.memberSet a := by
  have hua := (Finset.mem_filter.mp ha).2
  have hub := (Finset.mem_filter.mp hb).2
  obtain ⟨x,hx⟩ := family.nonempty u
  rcases family.laminar a b with hd | hs | hs
  · exact False.elim (Finset.disjoint_left.mp hd (hua.1 hx) (hub.1 hx))
  · exact Or.inl hs
  · exact Or.inr hs

theorem parent_some_iff (cardinality : Fin family.data.size → ℕ)
    (hcard : ∀v,cardinality v=(family.data.memberSet v).card)
    (u p : Fin family.data.size) :
    (family.data.selectParent cardinality u).val=some p ↔
      family.data.memberSet u⊂family.data.memberSet p ∧
      ∀v,family.data.memberSet u⊂family.data.memberSet v → family.data.memberSet p⊆family.data.memberSet v := by
  constructor
  · intro hp
    obtain ⟨hup,hmin⟩ := family.data.selectParent_spec cardinality u p hp
    refine ⟨hup,?_⟩
    intro v huv
    have hpv := hmin v huv
    rw [hcard,hcard] at hpv
    rcases family.supers_total u p v (Finset.mem_filter.mpr ⟨Finset.mem_univ p,hup⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ v,huv⟩) with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h hpv).symm.subset
  · rintro ⟨hup,hmin⟩
    cases he : (family.data.selectParent cardinality u).val with
    | none => exact False.elim ((family.data.selectParent_none cardinality u).mp he p hup)
    | some q =>
      obtain ⟨huq,hqmin⟩ := family.data.selectParent_spec cardinality u q he
      have hpq := hmin q huq
      have hqp := hqmin p hup
      rw [hcard,hcard] at hqp
      have hp_eq_q := family.injective (Finset.eq_of_subset_of_card_le hpq hqp)
      simp only [hp_eq_q]

/-- The number of strict supersets drops by exactly one at the selected parent. -/
theorem depth_parent (cardinality : Fin family.data.size → ℕ)
    (hcard : ∀v,cardinality v=(family.data.memberSet v).card)
    (u p : Fin family.data.size)
    (hp : (family.data.selectParent cardinality u).val=some p) :
    (family.supers u).card=(family.supers p).card+1 := by
  obtain ⟨hup,hmin⟩ := (family.parent_some_iff cardinality hcard u p).mp hp
  have heq : family.supers u=insert p (family.supers p) := by
    ext v
    simp only [supers,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro huv
      have hpv := hmin v huv
      by_cases hvp : v=p
      · exact Or.inl hvp
      · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hpv,fun he => hvp (family.injective he.symm)⟩)
    · rintro (rfl | hpv)
      · exact hup
      · exact lt_trans hup hpv
  have hn : p∉family.supers p := by simp [supers]
  rw [heq,Finset.card_insert_of_notMem hn]

structure ForestResult (family : StoredLaminarFamily n) where
  forest : RootedForest family.data.size
  parent_spec : ∀u p,forest.parent u=some p ↔
    family.data.memberSet u⊂family.data.memberSet p ∧
      ∀v,family.data.memberSet u⊂family.data.memberSet v → family.data.memberSet p⊆family.data.memberSet v
  depth_spec : ∀u,forest.depth u=(family.supers u).card

noncomputable def buildForest : Comp (ForestResult family) := by
  let cardinalities := family.data.buildCardinalities
  let parents := family.buildParents cardinalities.val
  let depths := family.buildDepths
  have hp : ∀u,parents.val u=(family.data.selectParent cardinalities.val u).val :=
    fun u => buildDependentTable_val _ u
  have hd : ∀u,depths.val u=(family.supers u).card := family.buildDepths_val
  let F : RootedForest family.data.size := {
    parent := parents.val
    depth := depths.val
    depth_root := by
      intro u hu
      rw [hd]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact (family.data.selectParent_none cardinalities.val u).mp (by simpa only [hp] using hu) v
        (Finset.mem_filter.mp hv).2
    depth_parent := by
      intro u p hup
      rw [hd,hd]
      exact family.depth_parent cardinalities.val family.data.buildCardinalities_correct u p (by simpa only [hp] using hup) }
  exact {
    val := {
      forest := F
      parent_spec := by
        intro u p
        change parents.val u=some p ↔ _
        rw [hp]
        exact family.parent_some_iff cardinalities.val family.data.buildCardinalities_correct u p
      depth_spec := hd }
    trace := cardinalities.trace++parents.trace++depths.trace }

noncomputable def buildRoots (F : RootedForest family.data.size) :
    Comp (Fin family.data.size → Fin family.data.size) :=
  Comp.bind (buildTreeQueries F) fun queries =>
    buildDependentTable fun u => queries.queryLA u 0 (Nat.zero_le _)

theorem buildRoots_val (F : RootedForest family.data.size) (u : Fin family.data.size) :
    (family.buildRoots F).val u=F.rootOf u := by
  simp only [buildRoots,Comp.bind_val',buildDependentTable_val,TreeQueryIndex.queryLA_val,RootedForest.rootOf]

namespace ForestResult
variable {family : StoredLaminarFamily n} (result : ForestResult family)

theorem parent_none_iff (u : Fin family.data.size) :
    result.forest.parent u=none ↔ ∀v,¬family.data.memberSet u⊂family.data.memberSet v := by
  constructor
  · intro hp v huv
    have hc : (family.supers u).card=0 :=
      (result.depth_spec u).symm.trans (result.forest.depth_root u hp)
    have he := Finset.card_eq_zero.mp hc
    have hm : v∈family.supers u := Finset.mem_filter.mpr ⟨Finset.mem_univ v,huv⟩
    rw [he] at hm
    cases hm
  · intro hn
    cases hp : result.forest.parent u with
    | none => rfl
    | some p => exact False.elim (hn p ((result.parent_spec u p).mp hp).1)

theorem ancestor_subset {a u : Fin family.data.size} (ha : result.forest.IsAncestor a u) :
    family.data.memberSet u⊆family.data.memberSet a := by
  let F := result.forest
  have hgen : ∀d (u : Fin family.data.size),F.depth u=d → F.IsAncestor a u →
      family.data.memberSet u⊆family.data.memberSet a := by
    intro d
    induction d with
    | zero =>
      intro u hd ha
      have hda : F.depth a=0 := by have:=ha.1;omega
      have he : a=u := by
        have hh := ha.2
        rw [hda,←hd,F.ancestorAt_depth] at hh
        exact hh.symm
      subst a
      exact Finset.Subset.refl _
    | succ d ih =>
      intro u hd ha
      cases hp : F.parent u with
      | none => have:=F.depth_root u hp;omega
      | some p =>
        by_cases he : a=u
        · subst a;exact Finset.Subset.refl _
        · have hdp : F.depth p=d := by have:=F.depth_parent u p hp;omega
          exact ((result.parent_spec u p).mp hp).1.1.trans
            (ih p hdp (F.isAncestor_of_parent_ne hp ha he))
  exact hgen _ u rfl ha

theorem root_spec (u : Fin family.data.size) :
    family.data.memberSet u⊆family.data.memberSet (result.forest.rootOf u) ∧
      ∀v,family.data.memberSet u⊆family.data.memberSet v →
        family.data.memberSet v⊆family.data.memberSet (result.forest.rootOf u) := by
  have hroot := result.ancestor_subset (result.forest.isAncestor_rootOf u)
  refine ⟨hroot,?_⟩
  intro v hv
  have hn := (result.parent_none_iff (result.forest.rootOf u)).mp (result.forest.parent_rootOf u)
  rcases family.laminar (result.forest.rootOf u) v with hd | hr | hr
  · obtain ⟨x,hx⟩ := family.nonempty u
    exact False.elim (Finset.disjoint_left.mp hd (hroot hx) (hv hx))
  · have he : family.data.memberSet (result.forest.rootOf u)=family.data.memberSet v := by
      by_contra hne
      exact hn v (Finset.ssubset_iff_subset_ne.mpr ⟨hr,hne⟩)
    exact he.symm.subset
  · exact hr

end ForestResult

private theorem sum_map_bound {α : Type} (f : α → ℕ) (bound : ℕ)
    (hb : ∀x,f x≤bound) (todo : List α) : (todo.map f).sum≤bound*todo.length := by
  induction todo with
  | nil => simp
  | cons x rest ih =>
    have hx := hb x
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith

theorem buildParents_cost (cardinality : Fin family.data.size → ℕ) :
    (family.buildParents cardinality).cost≤
      2*family.data.size+((14*n+12)*family.data.size+1)*family.data.size := by
  rw [buildParents,buildDependentTable_cost]
  have h := sum_map_bound (fun u => (family.data.selectParent cardinality u).cost)
    ((14*n+12)*family.data.size+1) (family.data.selectParent_cost cardinality) (List.finRange family.data.size)
  simp only [List.length_finRange] at h
  omega

theorem buildDepths_cost : family.buildDepths.cost≤
    2*family.data.size+((14*n+10)*family.data.size+3)*family.data.size := by
  let step := fun u => Comp.bind (collectClusterCandidates (family.data.testProperSubset u)
    (List.finRange family.data.size)) fun candidates => countStoredList candidates
  have hb : ∀u,(step u).cost≤(14*n+10)*family.data.size+3 := by
    intro u
    have hc := collectClusterCandidates_cost (family.data.testProperSubset u) (14*n+2)
      (fun v => le_of_eq (family.data.testProperSubset_cost u v)) (List.finRange family.data.size)
    have hl : (collectClusterCandidates (family.data.testProperSubset u) (List.finRange family.data.size)).val.length≤family.data.size := by
      rw [collectClusterCandidates_val]
      simpa only [List.length_finRange] using List.length_filter_le
        (fun v => (family.data.testProperSubset u v).val) (List.finRange family.data.size)
    simp only [List.length_finRange] at hc
    simp only [step,Comp.bind_cost',countStoredList_cost]
    nlinarith
  have h := sum_map_bound (fun u => (step u).cost) ((14*n+10)*family.data.size+3) hb (List.finRange family.data.size)
  simp only [List.length_finRange] at h
  unfold buildDepths
  rw [buildDependentTable_cost]
  change 2*family.data.size+((List.finRange family.data.size).map (fun u => (step u).cost)).sum≤_
  omega

theorem buildForest_cost : family.buildForest.cost≤
    (28*n+22)*family.data.size*family.data.size+(4*n+10)*family.data.size := by
  have hc := family.data.buildCardinalities_cost
  have hp := family.buildParents_cost family.data.buildCardinalities.val
  have hd := family.buildDepths_cost
  unfold buildForest
  simp only [Comp.cost,List.length_append]
  change family.data.buildCardinalities.cost+(family.buildParents family.data.buildCardinalities.val).cost+
    family.buildDepths.cost≤_
  nlinarith

theorem buildRoots_cost (F : RootedForest family.data.size) :
    (family.buildRoots F).cost≤1100*treeQueryOverhead*(family.data.size+1)+
      (15*treeQueryOverhead+2)*family.data.size := by
  have hq := buildTreeQueries_cost_le F
  have htable : ∀queries : TreeQueryIndex F,(buildDependentTable fun u => queries.queryLA u 0 (Nat.zero_le _)).cost≤
      (15*treeQueryOverhead+2)*family.data.size := by
    intro queries
    have h := sum_map_bound (fun u => (queries.queryLA u 0 (Nat.zero_le _)).cost) (15*treeQueryOverhead)
      (fun u => queries.queryLA_cost_le u 0 (Nat.zero_le _)) (List.finRange family.data.size)
    simp only [List.length_finRange] at h
    rw [buildDependentTable_cost]
    nlinarith
  simp only [buildRoots,Comp.bind_cost']
  exact Nat.add_le_add hq (htable _)

structure NavigationResult (family : StoredLaminarFamily n) where
  result : ForestResult family
  root : Fin family.data.size → Fin family.data.size
  root_eq : ∀u,root u=result.forest.rootOf u

/-- Consume the forest actually returned by the parent/depth constructor. -/
noncomputable def buildNavigation : Comp (NavigationResult family) :=
  Comp.bind family.buildForest fun result =>
    let roots := family.buildRoots result.forest
    ⟨⟨result,roots.val,family.buildRoots_val result.forest⟩,roots.trace⟩

theorem buildNavigation_cost : family.buildNavigation.cost≤
    (28*n+22)*family.data.size*family.data.size+(4*n+10)*family.data.size+
    1100*treeQueryOverhead*(family.data.size+1)+(15*treeQueryOverhead+2)*family.data.size := by
  have hf := family.buildForest_cost
  have hr := family.buildRoots_cost family.buildForest.val.forest
  simp only [buildNavigation,Comp.bind_cost']
  change family.buildForest.cost+(family.buildRoots family.buildForest.val.forest).cost≤_
  omega

end StoredLaminarFamily
end SSSP.Primitives
