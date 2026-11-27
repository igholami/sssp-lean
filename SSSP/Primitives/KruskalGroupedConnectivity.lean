import SSSP.Primitives.KruskalMergePrefixes
import SSSP.Primitives.GroupedConnectivity

/-! Connectivity of one reconstruction stream restricted to a component group.
This is proof-only: the implementation still executes one union-find pass. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem kruskalUnionOps_mem {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (u v : Fin n) : UFOp.union u v ∈ kruskalUnionOps events ↔
      ∃e∈events,e.src=u ∧ e.dst=v := by
  constructor
  · intro h
    obtain ⟨e,he,heq⟩ := List.mem_map.mp h
    exact ⟨e,he,(UFOp.union.inj heq).1,(UFOp.union.inj heq).2⟩
  · rintro ⟨e,he,hs,ht⟩
    exact List.mem_map.mpr ⟨e,he,by simp only [hs,ht]⟩

 theorem kruskalUnionOps_preserves_group {n k : ℕ} {β : Type} (group : Fin n → β)
    (events : List (KruskalMergeEvent n k))
    (stable : ∀e∈events,group e.src=group e.dst) :
    ∀u v,UFOp.union u v∈kruskalUnionOps events → group u=group v := by
  intro u v h
  obtain ⟨e,he,rfl,rfl⟩ := (kruskalUnionOps_mem events u v).mp h
  exact stable e he

 theorem kruskalUnionOps_group {n k : ℕ} {β : Type} (group : Fin n → β)
    (events : List (KruskalMergeEvent n k))
    (stable : ∀e∈events,group e.src=group e.dst)
    {u v : Fin n} (h : ufEquiv (kruskalUnionOps events) u v) : group u=group v :=
  eqvGen_preserves_group group (kruskalUnionOps_preserves_group group events stable) h

 theorem kruskalUnionOps_filter_group {n k : ℕ} {β : Type} (group : Fin n → β)
    (events : List (KruskalMergeEvent n k))
    (stable : ∀e∈events,group e.src=group e.dst)
    (keep : KruskalMergeEvent n k → Bool) (g : β)
    (all : ∀e∈events,group e.src=g → keep e=true)
    {u v : Fin n} (hu : group u=g) :
    ufEquiv (kruskalUnionOps events) u v ↔
      ufEquiv (kruskalUnionOps (events.filter keep)) u v := by
  apply eqvGen_congr_in_group group
    (kruskalUnionOps_preserves_group group events stable)
    (kruskalUnionOps_preserves_group group (events.filter keep)
      (fun e he => stable e (List.mem_filter.mp he).1)) g ?_ hu
  intro a b ha
  constructor
  · intro h
    obtain ⟨e,he,hs,ht⟩ := (kruskalUnionOps_mem events a b).mp h
    exact (kruskalUnionOps_mem (events.filter keep) a b).mpr
      ⟨e,List.mem_filter.mpr ⟨he,all e he (by rw [hs];exact ha)⟩,hs,ht⟩
  · intro h
    obtain ⟨e,he,hs,ht⟩ := (kruskalUnionOps_mem (events.filter keep) a b).mp h
    exact (kruskalUnionOps_mem events a b).mpr ⟨e,(List.mem_filter.mp he).1,hs,ht⟩

 theorem kruskalUnionOps_append_other_group {n k : ℕ} {β : Type} (group : Fin n → β)
    (events : List (KruskalMergeEvent n k)) (e : KruskalMergeEvent n k)
    (stable : ∀f∈events,group f.src=group f.dst) (hstable : group e.src=group e.dst)
    {u v : Fin n} (hother : group u≠group e.src) :
    ufEquiv (kruskalUnionOps (events++[e])) u v ↔
      ufEquiv (kruskalUnionOps events) u v := by
  have hstable' : ∀f∈events++[e],group f.src=group f.dst := by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact stable f hf
    · obtain rfl := List.mem_singleton.mp hf
      exact hstable
  apply eqvGen_congr_in_group group
    (kruskalUnionOps_preserves_group group (events++[e]) hstable')
    (kruskalUnionOps_preserves_group group events stable) (group u) ?_ rfl
  intro a b ha
  constructor
  · intro h
    obtain ⟨f,hf,hs,ht⟩ := (kruskalUnionOps_mem (events++[e]) a b).mp h
    rcases List.mem_append.mp hf with hf|hf
    · exact (kruskalUnionOps_mem events a b).mpr ⟨f,hf,hs,ht⟩
    · obtain rfl := List.mem_singleton.mp hf
      exact False.elim (hother (ha.symm.trans (congrArg group hs).symm))
  · intro h
    obtain ⟨f,hf,hs,ht⟩ := (kruskalUnionOps_mem events a b).mp h
    exact (kruskalUnionOps_mem (events++[e]) a b).mpr ⟨f,List.mem_append_left _ hf,hs,ht⟩

end SSSP.Primitives
