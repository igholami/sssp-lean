import SSSP.Primitives.TerminalExpansionBottleneckCases

/-! A boundary below all cross-component attachments has exactly the inner
threshold relation, including targets in other components. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
variable {n k s : ℕ} {base : RootedForest n} {inner : RootedForest k}
    {baseHeight : Fin n→ℝ} {innerHeight : Fin k→ℝ}
    {terminal : Fin s→Fin k} {label : Fin s→Fin n}
    (out : TerminalForestExpansion base inner baseHeight innerHeight terminal label)
    (hroots : ∀u v,inner.parent u=none →inner.parent v=none → out.labels.owner u=out.labels.owner v →u=v)
    (hleaf : ∀r q,base.parent q≠some (out.labels.owner r))

include hroots hleaf in
theorem TerminalForestExpansion.thresholds_inner
    (u v : Fin s) (H : ℝ)
    (labels_same : label u=label v ↔ inner.sameComponent (terminal u) (terminal v))
    (above : label u≠label v → (H : WithTop ℝ)<forestBottleneckValue base baseHeight label u v) :
    (forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(H : WithTop ℝ) ↔
      forestBottleneckValue inner innerHeight terminal u v<(H : WithTop ℝ)) ∧
    (forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(H : WithTop ℝ) ↔
      forestBottleneckValue inner innerHeight terminal u v≤(H : WithTop ℝ)) := by
  by_cases hc : inner.sameComponent (terminal u) (terminal v)
  · rw [out.bottleneck_inner hroots hleaf hc]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · have hnone : inner.lca (terminal u) (terminal v)=none := (inner.lca_eq_none_iff _ _).mpr hc
    have hdiff : label u≠label v := fun he => hc (labels_same.mp he)
    have habove := above hdiff
    rw [out.bottleneck_cross hroots hleaf hnone hdiff]
    have hvalue : forestBottleneckValue inner innerHeight terminal u v=⊤ := by simp only [forestBottleneckValue,hnone]
    rw [hvalue]
    refine ⟨iff_of_false (not_lt_of_ge habove.le) (by simp),iff_of_false (not_le_of_gt habove) (by simp)⟩

include hroots hleaf in
theorem TerminalForestExpansion.thresholds_global
    (u v : Fin s) (H : ℝ) (hH : 0<H)
    (labels_same : label u=label v ↔ inner.sameComponent (terminal u) (terminal v))
    (zero : baseHeight (label u)=0)
    (inner_below : inner.sameComponent (terminal u) (terminal v) →
      forestBottleneckValue inner innerHeight terminal u v<(H : WithTop ℝ)) :
    (forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v<(H : WithTop ℝ) ↔
      forestBottleneckValue base baseHeight label u v<(H : WithTop ℝ)) ∧
    (forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v≤(H : WithTop ℝ) ↔
      forestBottleneckValue base baseHeight label u v≤(H : WithTop ℝ)) := by
  by_cases hc : inner.sameComponent (terminal u) (terminal v)
  · rw [out.bottleneck_inner hroots hleaf hc]
    have he := labels_same.mpr hc
    have hz : forestBottleneckValue base baseHeight label u v=(0 : WithTop ℝ) := by
      unfold forestBottleneckValue
      rw [←he,base.lca_self]
      exact congrArg (fun r : ℝ => (r : WithTop ℝ)) zero
    have hb : (0 : WithTop ℝ)<(H : WithTop ℝ) := WithTop.coe_lt_coe.mpr hH
    exact ⟨iff_of_true (inner_below hc) (by rw [hz];exact hb),
      iff_of_true (inner_below hc).le (by rw [hz];exact hb.le)⟩
  · have hnone : inner.lca (terminal u) (terminal v)=none := (inner.lca_eq_none_iff _ _).mpr hc
    have hdiff : label u≠label v := fun he => hc (labels_same.mp he)
    rw [out.bottleneck_cross hroots hleaf hnone hdiff]
    exact ⟨Iff.rfl,Iff.rfl⟩

end SSSP.Primitives
