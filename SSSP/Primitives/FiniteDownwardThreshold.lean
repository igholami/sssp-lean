import SSSP.Primitives.FiniteThresholdGap

/-! Every downward predicate on a finite weighted graph has an equivalent
strict threshold below a supplied strict cap. The witness is erased. -/
set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

theorem finite_downward_threshold (weights : List ℝ) (P : ℝ→Prop)
    (hzero : P 0) (hdown : ∀{a c},a≤c → P c → P a)
    (cap : ℝ) (hcap : 0<cap) (hbound : ∀x∈weights,P x → x<cap) :
    ∃V : ℝ,0<V ∧ V<cap ∧ ∀x∈weights,(x<V ↔ P x) := by
  let selected := insert 0 (weights.toFinset.filter P)
  have hnonempty : selected.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let last := selected.max' hnonempty
  have hlast : P last := by
    have hm : last∈selected := Finset.max'_mem selected hnonempty
    rcases Finset.mem_insert.mp hm with he|hm
    · rw [he]
      exact hzero
    · exact (Finset.mem_filter.mp hm).2
  have hlastcap : last<cap := by
    have hm : last∈selected := Finset.max'_mem selected hnonempty
    rcases Finset.mem_insert.mp hm with he|hm
    · rw [he]
      exact hcap
    · have hh := Finset.mem_filter.mp hm
      exact hbound last (List.mem_toFinset.mp hh.1) hh.2
  have hlast0 : 0≤last := Finset.le_max' selected 0 (Finset.mem_insert_self _ _)
  obtain ⟨V,hV,hVcap,hgap⟩ := finite_weights_closed_window weights last cap hlastcap
  refine ⟨V,hlast0.trans_lt hV,hVcap,?_⟩
  intro x hx
  rw [hgap x hx]
  constructor
  · intro h
    exact hdown h hlast
  · intro h
    apply Finset.le_max' selected x
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,h⟩)

end SSSP.Primitives
