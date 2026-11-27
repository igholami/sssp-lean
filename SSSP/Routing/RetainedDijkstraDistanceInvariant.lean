import SSSP.Routing.RetainedDijkstraLabelUpdates
import SSSP.Routing.RetainedDijkstraMinimum
import SSSP.Routing.RetainedDijkstraInitializationSpec

/-! Mathematical shortest-label loop invariant. All fields are propositions;
the program itself retains only current scalar columns and the counted heap. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing.DijkstraAnalysis
open SSSP.Model SSSP.Primitives

structure DistanceInvariant {capacity : ℕ} (G : Multigraph) (source : Fin G.n)
    {live : List (ScalarSpan capacity)} (state : RetainedDijkstraState capacity G.n live) : Prop where
  queue : state.QueueInvariant
  source_zero : label state source=(0:ℝ)
  admissible : ∀vertex,G.dist source vertex≤label state vertex
  exact_settled : ∀vertex,settled state vertex=true→label state vertex=G.dist source vertex
  frontier : ∀vertex,settled state vertex=true→∀edge∈G.adj vertex,
    label state (G.otherEnd vertex edge)≤label state vertex+(G.w edge : WithTop ℝ)

 theorem buildRetainedDijkstraState_distanceInvariant {capacity : ℕ} {G : Multigraph}
    (sizeWord : ℕ) (size_eq : sizeWord=G.n) (source : Fin G.n)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (space : before.cursor+12+4*sizeWord≤capacity) :
    DistanceInvariant G source (buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val.current :=by
  let state:=(buildRetainedDijkstraState sizeWord size_eq source before live bounded disjoint space).val.current
  have labels:=buildRetainedDijkstraState_labels sizeWord size_eq source before live bounded disjoint space
  have atVertex (query : Fin G.n) : label state query=(if source=query then (0:WithTop ℝ) else ⊤) :=by
    have values:=labels query
    unfold label
    simp only [readRetainedScalar_val]
    rw [values.1,values.2.2.1]
    by_cases same : source=query <;>simp [same,WithTop.coe_zero]
  have noneSettled (query : Fin G.n) : settled state query=false :=by
    unfold settled
    rw [readRetainedScalar_val]
    exact (labels query).2.1
  refine ⟨buildRetainedDijkstraState_queueInvariant sizeWord size_eq source before live bounded disjoint space,?_,?_,?_,?_⟩
  · rw [atVertex]
    simp
  · intro vertex
    rw [atVertex]
    by_cases same : source=vertex
    · subst vertex
      rw [G.dist_self]
      simp
    · rw [if_neg same]
      exact le_top
  · intro vertex processed
    rw [noneSettled] at processed
    contradiction
  · intro vertex processed
    rw [noneSettled] at processed
    contradiction

end SSSP.Routing.DijkstraAnalysis
