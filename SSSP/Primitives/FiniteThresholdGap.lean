import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Erased finite threshold witnesses; no threshold selection is executed by
the algorithm. -/
set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

theorem finite_weights_closed_window (weights : List ℝ) (W cap : ℝ) (hcap : W<cap) :
    ∃V : ℝ,W<V ∧ V<cap ∧ ∀x∈weights,(x<V ↔ x≤W) := by
  let candidates := insert cap (weights.toFinset.filter fun x => W<x)
  have hnonempty : candidates.Nonempty := ⟨cap,Finset.mem_insert_self _ _⟩
  let next := candidates.min' hnonempty
  have hnext : W<next := by
    have hm : next∈candidates := Finset.min'_mem candidates hnonempty
    rcases Finset.mem_insert.mp hm with he|hm
    · rw [he]
      exact hcap
    · exact (Finset.mem_filter.mp hm).2
  have hnextcap : next≤cap := Finset.min'_le candidates cap (Finset.mem_insert_self _ _)
  refine ⟨(W+next)/2,by linarith,by linarith,?_⟩
  intro x hx
  constructor
  · intro h
    by_contra hn
    have hg : W<x := lt_of_not_ge hn
    have hm : x∈candidates := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hg⟩)
    have hm' : next≤x := Finset.min'_le candidates x hm
    linarith
  · intro h
    linarith

end SSSP.Primitives
