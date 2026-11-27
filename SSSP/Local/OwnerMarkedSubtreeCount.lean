import SSSP.Local.OwnerDecomposition

/-! Erased subtree-count identities for an arbitrary stored mark predicate.
These facts justify the physical parent-scatter used for Steiner closure. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open scoped BigOperators

noncomputable def markedSubtreeCount {n : ℕ} (F : RootedTree n) (marked : Fin n→Bool) (v : Fin n) : ℕ :=by
  classical
  exact ((F.descSet v).filter fun u=>marked u=true).card

private theorem listSum_toFinset {α : Type} [DecidableEq α] (f : α→ℕ)
    (xs : List α) (distinct : xs.Nodup) : (xs.map f).sum=∑x∈xs.toFinset,f x :=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
      obtain ⟨absent,tail⟩:=List.nodup_cons.mp distinct
      simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
      rw [Finset.sum_insert (by simpa only [List.mem_toFinset] using absent),ih tail]

 theorem markedSubtreeCount_eq {n : ℕ} (F : RootedTree n) (marked : Fin n→Bool) (v : Fin n) :
    markedSubtreeCount F marked v=(if marked v then 1 else 0)+
      ((F.children v).map (markedSubtreeCount F marked)).sum :=by
  classical
  have noSelf : v∉((F.children v).toFinset.biUnion F.descSet).filter fun x=>marked x=true :=by
    simp only [Finset.mem_filter,Finset.mem_biUnion,List.mem_toFinset,F.mem_children_iff,RootedTree.descSet,
      Finset.mem_univ,true_and,not_and]
    rintro ⟨c,parent,ancestor⟩ _
    have :=F.depth_parent c v parent
    have :=ancestor.1
    omega
  have filterUnion : ((F.children v).toFinset.biUnion F.descSet).filter (fun x=>marked x=true)=
      (F.children v).toFinset.biUnion (fun c=>(F.descSet c).filter fun x=>marked x=true) :=by
    ext x
    simp only [Finset.mem_filter,Finset.mem_biUnion]
    tauto
  have disjoint : Set.PairwiseDisjoint ((F.children v).toFinset : Set (Fin n))
      (fun c=>(F.descSet c).filter fun x=>marked x=true) :=by
    intro c₁ hc₁ c₂ hc₂ different
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_coe,List.mem_toFinset,F.mem_children_iff] at hc₁ hc₂
    simp only [Finset.mem_filter,RootedTree.descSet,Finset.mem_univ,true_and] at hx₁ hx₂
    have :=F.depth_parent c₁ v hc₁
    have :=F.depth_parent c₂ v hc₂
    exact different (F.isAncestor_of_eq_depth hx₁.1 hx₂.1 (by omega))
  have sumEq : ((F.children v).map (markedSubtreeCount F marked)).sum=
      (((F.children v).toFinset.biUnion F.descSet).filter fun x=>marked x=true).card :=by
    rw [filterUnion,Finset.card_biUnion disjoint,listSum_toFinset _ _ (F.children_nodup v)]
    rfl
  change ((F.descSet v).filter fun u=>marked u=true).card=
    (if marked v then 1 else 0)+((F.children v).map (markedSubtreeCount F marked)).sum
  rw [F.descSet_partition,Finset.filter_insert]
  by_cases own : marked v=true
  · simp only [own,↓reduceIte,Finset.card_insert_of_notMem noSelf]
    rw [←sumEq]
    omega
  · simp only [own,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
    exact sumEq.symm

 theorem markedSubtreeCount_le {n : ℕ} (F : RootedTree n) (marked : Fin n→Bool) (v : Fin n) :
    markedSubtreeCount F marked v≤n :=by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using Finset.card_le_univ (F.descSet v))

end SSSP.Local
