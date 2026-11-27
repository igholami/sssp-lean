import SSSP.Local.OwnerSteinerEdgeMembership
import SSSP.Local.OwnerActiveParentNeighbors

/-! The active-parent-edge degree sum is exactly the paper's Steiner degree
where needed, and degree at least three forces Steiner membership. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} (T : SpanningTree G.toMultigraph) (root : Fin G.n) (b : ℕ)
  (active : Fin G.n→Prop)
  (activeSpec : ∀v,active v ↔∃p,(rootedOfTree T root).parent v=some p ∧v∈steinerSet G T b ∧p∈steinerSet G T b)

include activeSpec

 theorem activeParentNeighbors_source_mem_steiner (u v : Fin G.n)
    (member : v∈activeParentNeighbors (rootedOfTree T root) active u) : u∈steinerSet G T b :=by
  unfold activeParentNeighbors at member
  rcases List.mem_append.mp member with child|parent
  · have hp:=((rootedOfTree T root).mem_children_iff u v).mp (List.mem_filter.mp child).1
    obtain ⟨p,parentEq,own,above⟩:=(activeSpec v).mp (of_decide_eq_true (List.mem_filter.mp child).2)
    have same : u=p:=Option.some.inj (hp.symm.trans parentEq)
    rw [same]
    exact above
  · cases hp : (rootedOfTree T root).parent u with
    | none=>simp only [hp,List.not_mem_nil] at parent
    | some p=>
        by_cases enabled : active u
        · obtain ⟨q,parentEq,own,above⟩:=(activeSpec u).mp enabled
          exact own
        · simp only [hp,enabled,↓reduceIte,List.not_mem_nil] at parent

 theorem activeParentNeighbors_steiner_eq (u : Fin G.n) (inside : u∈steinerSet G T b) :
    (activeParentNeighbors (rootedOfTree T root) active u).toFinset=steinerNeighbors G T b u :=by
  ext v
  rw [List.mem_toFinset]
  unfold activeParentNeighbors
  rw [List.mem_append]
  constructor
  · rintro (child|parent)
    · have hp:=((rootedOfTree T root).mem_children_iff u v).mp (List.mem_filter.mp child).1
      obtain ⟨p,parentEq,own,above⟩:=(activeSpec v).mp (of_decide_eq_true (List.mem_filter.mp child).2)
      obtain ⟨e,he,step,edge,depth,path⟩:=treeParent_some_spec T root v u hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,own,e,he,G.toMultigraph.edgeStep_symm step⟩
    · cases hp : (rootedOfTree T root).parent u with
      | none=>simp only [hp,List.not_mem_nil] at parent
      | some p=>
          by_cases enabled : active u
          · have same : v=p:=by simpa only [hp,enabled,↓reduceIte,List.mem_singleton] using parent
            subst v
            obtain ⟨q,parentEq,own,above⟩:=(activeSpec u).mp enabled
            have equal : p=q:=Option.some.inj (hp.symm.trans parentEq)
            have parentInside : p∈steinerSet G T b:=by rw [equal];exact above
            obtain ⟨e,he,step,edge,depth,path⟩:=treeParent_some_spec T root u p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,parentInside,e,he,step⟩
          · simp only [hp,enabled,↓reduceIte,List.not_mem_nil] at parent
  · intro member
    obtain ⟨neighbor,e,he,step⟩:=(Finset.mem_filter.mp member).2
    rcases rootedOfTree_edge_orient T root he step with parent|child
    · right
      have enabled : active u:=(activeSpec u).mpr ⟨v,parent,inside,neighbor⟩
      simp only [parent,enabled,↓reduceIte,List.mem_singleton]
    · left
      apply List.mem_filter.mpr
      refine ⟨((rootedOfTree T root).mem_children_iff u v).mpr child,?_⟩
      exact decide_eq_true ((activeSpec v).mpr ⟨u,child,neighbor,inside⟩)

 theorem parentDegree_sum_pivot_iff (u : Fin G.n) :
    (u∈markSetA0 G T b ∨3≤((List.finRange G.n).map fun v=>if active v then
      (if v=u then (1:ℕ) else 0)+(if (rootedOfTree T root).parent v=some u then 1 else 0) else 0).sum) ↔
      u∈pivotSetA G T b :=by
  let neighbors:=activeParentNeighbors (rootedOfTree T root) active u
  let degree:=((List.finRange G.n).map fun v=>if active v then
    (if v=u then (1:ℕ) else 0)+(if (rootedOfTree T root).parent v=some u then 1 else 0) else 0).sum
  have sumEq : degree=neighbors.length:=parentDegree_sum_eq_neighbors (rootedOfTree T root) active
    (by intro v enabled;obtain ⟨p,hp,own,above⟩:=(activeSpec v).mp enabled;exact ⟨p,hp⟩) u
  have distinct : neighbors.Nodup:=activeParentNeighbors_nodup (rootedOfTree T root) active u
  have cardinality : ∀inside : u∈steinerSet G T b,(steinerNeighbors G T b u).card=neighbors.length :=by
    intro inside
    rw [←activeParentNeighbors_steiner_eq T root b active activeSpec u inside,List.toFinset_card_of_nodup distinct]
  change (u∈markSetA0 G T b ∨3≤degree) ↔_
  constructor
  · rintro (initial|large)
    · exact Finset.mem_union_left _ initial
    · have inside : u∈steinerSet G T b :=by
        cases hn : neighbors with
        | nil=>simp only [hn,List.length_nil] at sumEq;omega
        | cons v vs=>
            apply activeParentNeighbors_source_mem_steiner T root b active activeSpec u v
            change v∈neighbors
            rw [hn]
            exact List.mem_cons_self
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside,by have:=cardinality inside;omega⟩)
  · intro member
    rcases Finset.mem_union.mp member with initial|branch
    · exact Or.inl initial
    · obtain ⟨inside,large⟩:=(Finset.mem_filter.mp branch).2
      exact Or.inr (by have:=cardinality inside;omega)

end SSSP.Local
