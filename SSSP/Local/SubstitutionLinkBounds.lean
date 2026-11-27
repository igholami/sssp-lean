import SSSP.Local.SubstitutionLinkCount
import SSSP.Local.PartitionAtomBounds

/-! A structural backend link bound propagates through actual atom capping and
substitution. Production supplies this from the actual physical-arc link pass. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

private theorem conditional_sum_eq_subtype {α : Type} [Fintype α] (predicate : α→Prop) [DecidablePred predicate]
    (count : ∀a,predicate a→ℕ) :
    (∑a,if ha : predicate a then count a ha else 0)=∑a : {a //predicate a},count a.val a.property := by
  let f := fun a =>if ha : predicate a then count a ha else 0
  calc
    _ = ∑a∈Finset.univ.filter predicate,f a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : predicate a <;> simp only [f,ha,↓reduceDIte,↓reduceIte]
    _ = _ := by
      rw [Finset.sum_subtype (p:=predicate) (Finset.univ.filter predicate) (by simp)]
      apply Finset.sum_congr rfl
      intro a _
      simp only [f,a.property,↓reduceDIte]

 theorem substituteAtomsUsing_links_le {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (buildLocal : (G : PosGraph)→Comp (LocalHierarchyResult G))
    (links : ∀G,(buildLocal G).val.H.links.length≤(buildLocal G).val.D.M) :
    (substituteAtomsUsing PH buildLocal).val.H'.links.length≤PH.links.length+8*D.M+7*D.N := by
  have perAtom : ∀p (hp : PH.isAtom p=true),
      (capLocalHierarchy (PH.atom p hp) (buildLocal (PH.atom p hp).graph).val).val.H.links.length≤
        8*(PH.atom p hp).graph.m+7*(PH.atom p hp).graph.n := by
    intro p hp
    let result := (buildLocal (PH.atom p hp).graph).val
    have hc := capLocalHierarchy_links_length_bound (PH.atom p hp) result
    have hl := links (PH.atom p hp).graph
    have hn := result.N_le
    have hm := result.M_le
    change result.H.links.length≤result.D.M at hl
    change (capLocalHierarchy (PH.atom p hp) result).val.H.links.length≤_
    omega
  rw [substituteAtomsUsing_links_length]
  have hsum : ((List.finRange PH.numParts).map (fun p =>if hp : PH.isAtom p=true then
      (capLocalHierarchy (PH.atom p hp) (buildLocal (PH.atom p hp).graph).val).val.H.links.length else 0)).sum=
      ∑p : {p : Fin PH.numParts //PH.isAtom p=true},
        (capLocalHierarchy (PH.atom p.val p.property) (buildLocal (PH.atom p.val p.property).graph).val).val.H.links.length := by
    calc
      _ = ∑p : Fin PH.numParts,if hp : PH.isAtom p=true then
          (capLocalHierarchy (PH.atom p hp) (buildLocal (PH.atom p hp).graph).val).val.H.links.length else 0 := by
        simp only [←List.sum_ofFn,List.ofFn_eq_map]
      _ = _ := conditional_sum_eq_subtype (fun p : Fin PH.numParts =>PH.isAtom p=true) _
  rw [hsum]
  have bound : (∑p : {p : Fin PH.numParts //PH.isAtom p=true},
        (capLocalHierarchy (PH.atom p.val p.property) (buildLocal (PH.atom p.val p.property).graph).val).val.H.links.length)≤8*D.M+7*D.N := by
    calc
      _ ≤ ∑p : {p : Fin PH.numParts //PH.isAtom p=true},
          (8*(PH.atom p.val p.property).graph.m+7*(PH.atom p.val p.property).graph.n) :=
        Finset.sum_le_sum (fun p _ =>perAtom p.val p.property)
      _ = 8*(∑p : {p : Fin PH.numParts //PH.isAtom p=true},(PH.atom p.val p.property).graph.m)+
          7*(∑p : {p : Fin PH.numParts //PH.isAtom p=true},(PH.atom p.val p.property).graph.n) := by
        simp only [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 8 PH.atom_edges_sum_le)
        (Nat.mul_le_mul_left 7 PH.atom_vertices_sum_le)
  omega

end SSSP.Local
