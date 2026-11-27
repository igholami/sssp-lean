import SSSP.Local.FlattenedForestHeightOrder
import SSSP.Local.FlattenedForestThresholds

/-! The flattened LCA separates strict thresholds. These facts use returned
classes and forest parents, rather than choosing semantic threshold clusters. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem flattened_raw_lca {n states : ℕ} (source : GriddedJoinForest n)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (s t : Fin states) (C : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hC : flat.rewired.forest.lca (terminal s) (terminal t)=some C) :
    ∃R,source.source.forest.lca (terminal s) (terminal t)=some R ∧ source.classes C=source.classes R := by
  rw [flat.lca_terminal] at hC
  cases hr : source.source.forest.lca (terminal s) (terminal t) with
  | none=>simp only [hr,Option.bind_none] at hC;cases hC
  | some R=>
    have hn : flat.rewired.nearest R=some C := by simpa only [hr,Option.bind_some] using hC
    exact ⟨R,rfl,flat.nearest_class R C hn⟩

 theorem flattened_lca_raw_lower {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (s t : Fin states) (C : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hC : flat.rewired.forest.lca (terminal s) (terminal t)=some C) :
    (roundedForestHeight source hn C:WithTop ℝ)≤
      forestBottleneckValue source.source.forest source.source.merges.height terminal s t := by
  obtain ⟨R,hR,hclass⟩ := flattened_raw_lca source terminal flat s t C hC
  simp only [forestBottleneckValue,hR,WithTop.coe_le_coe]
  rw [roundedForestHeight_class_eq source hn C R hclass]
  exact (roundedForestHeight_approx source hn R).1

 theorem flattened_lca_raw_upper_strict {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀u,0≤source.source.merges.height u)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (s t : Fin states) (C : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hC : flat.rewired.forest.lca (terminal s) (terminal t)=some C)
    (W : ℝ) (hW : 0<W) (hCW : 2*roundedForestHeight source hn C≤W) :
    forestBottleneckValue source.source.forest source.source.merges.height terminal s t<(W:WithTop ℝ) := by
  obtain ⟨R,hR,hclass⟩ := flattened_raw_lca source terminal flat s t C hC
  simp only [forestBottleneckValue,hR,WithTop.coe_lt_coe]
  have he := roundedForestHeight_class_eq source hn C R hclass
  by_cases hp : 0<source.source.merges.height R
  · have hb := (roundedForestHeight_bounds source hn R hp).2.2
    rw [←he] at hb
    exact lt_of_lt_of_le hb hCW
  · have hz : source.source.merges.height R=0 := le_antisymm (not_lt.mp hp) (hn R)
    rw [hz];exact hW

end SSSP.Local
