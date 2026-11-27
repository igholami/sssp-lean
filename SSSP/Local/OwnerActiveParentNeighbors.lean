import SSSP.Local.OwnerParentDegreeSum

/-! A proof-only neighbor list for the active parent-edge relation. The
implementation computes degrees by addressed scatters, not by building this
list. It has no repeated neighbor and has at most n entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open scoped Classical

noncomputable def activeParentNeighbors {n : ℕ} (F : RootedTree n) (active : Fin n→Prop) (u : Fin n) : List (Fin n) :=
  ((F.children u).filter fun v=>decide (active v))++
    match F.parent u with
    | none=>[]
    | some p=>if active u then [p] else []

 theorem parentDegree_sum_eq_neighbors {n : ℕ} (F : RootedTree n) (active : Fin n→Prop)
    (present : ∀u,active u →∃p,F.parent u=some p) (u : Fin n) :
    ((List.finRange n).map fun v=>if active v then
      (if v=u then (1:ℕ) else 0)+(if F.parent v=some u then 1 else 0) else 0).sum=
      (activeParentNeighbors F active u).length :=by
  rw [parentDegree_sum]
  unfold activeParentNeighbors
  rw [List.length_append]
  cases parentEq : F.parent u with
  | none=>
      have inactive : ¬active u :=by
        intro enabled
        obtain ⟨p,hp⟩:=present u enabled
        rw [parentEq] at hp
        cases hp
      simp only [inactive,↓reduceIte,List.length_nil,Nat.add_zero,Nat.zero_add]
  | some p=>
      by_cases enabled : active u <;> simp only [enabled,↓reduceIte,List.length_singleton,List.length_nil]
      all_goals omega

 theorem activeParentNeighbors_nodup {n : ℕ} (F : RootedTree n) (active : Fin n→Prop) (u : Fin n) :
    (activeParentNeighbors F active u).Nodup :=by
  have childrenDistinct:=((F.children_nodup u).filter fun v=>decide (active v))
  unfold activeParentNeighbors
  cases parentEq : F.parent u with
  | none=>simpa only [List.append_nil] using childrenDistinct
  | some p=>
      by_cases enabled : active u
      · simp only [enabled,↓reduceIte]
        apply List.nodup_append.mpr
        refine ⟨childrenDistinct,by simp,?_⟩
        intro v child w inParent equal
        subst w
        have same : v=p:=List.mem_singleton.mp inParent
        subst v
        have childParent:=(F.mem_children_iff u p).mp (List.mem_filter.mp child).1
        have first:=F.depth_parent u p parentEq
        have second:=F.depth_parent p u childParent
        omega
      · simpa only [enabled,↓reduceIte,List.append_nil] using childrenDistinct

 theorem parentDegree_sum_le_nodes {n : ℕ} (F : RootedTree n) (active : Fin n→Prop)
    (present : ∀u,active u →∃p,F.parent u=some p) (u : Fin n) :
    ((List.finRange n).map fun v=>if active v then
      (if v=u then (1:ℕ) else 0)+(if F.parent v=some u then 1 else 0) else 0).sum≤n :=by
  rw [parentDegree_sum_eq_neighbors F active present u]
  simpa only [Fintype.card_fin] using (activeParentNeighbors_nodup F active u).length_le_card

end SSSP.Local
