import SSSP.Local.ForestClassFlattening
import SSSP.Local.RoundedForestThresholds

/-! Equal-class suppression preserves the rounded terminal bottleneck exactly;
combined with the grid bounds this gives the factor-two threshold sandwich. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem flattenedForestBottleneck_eq {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (s t : Fin states) :
    forestBottleneckValue flat.rewired.forest (roundedForestHeight source hn) terminal s t=
      forestBottleneckValue source.source.forest (roundedForestHeight source hn) terminal s t := by
  unfold forestBottleneckValue
  cases he : source.source.forest.lca (terminal s) (terminal t) with
  | none=>rw [flat.lca_terminal,he];rfl
  | some C=>
    obtain ⟨R,hR,hclass⟩ := flat.lca_class s t C he
    rw [hR]
    exact congrArg (fun x : ℝ=>(x:WithTop ℝ)) (roundedForestHeight_class_eq source hn R C hclass)

 theorem flattenedForestThreshold_forward {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (s t : Fin states) (W : ℝ)
    (h : forestBottleneckValue source.source.forest source.source.merges.height terminal s t≤(W:WithTop ℝ)) :
    forestBottleneckValue flat.rewired.forest (roundedForestHeight source hn) terminal s t≤(W:WithTop ℝ) := by
  rw [flattenedForestBottleneck_eq source hn terminal flat s t]
  exact roundedForestThreshold_forward source hn terminal s t W h

 theorem flattenedForestThreshold_backward {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (s t : Fin states) (W : ℝ)
    (h : forestBottleneckValue flat.rewired.forest (roundedForestHeight source hn) terminal s t≤(W:WithTop ℝ)) :
    forestBottleneckValue source.source.forest source.source.merges.height terminal s t≤((2*W:ℝ):WithTop ℝ) := by
  rw [flattenedForestBottleneck_eq source hn terminal flat s t] at h
  exact roundedForestThreshold_backward source hn terminal s t W h

end SSSP.Local
