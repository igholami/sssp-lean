import SSSP.Local.FlattenedStrictThresholds

/-! Children of the computed class-flattened forest have strictly smaller raw
terminal bottlenecks than the parent's rounded height. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem flattened_child_height_gap {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀r∈source.source.records,0≤r.2.2)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hz : ∀s,source.source.merges.height (terminal s)=0)
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (c C : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hc : flat.rewired.forest.parent c=some C)
    (hC : 0<roundedForestHeight source (source.source.height_nonnegative hn) C) :
    2*roundedForestHeight source (source.source.height_nonnegative hn) c≤
      roundedForestHeight source (source.source.height_nonnegative hn) C := by
  by_cases ht : flat.terminalFlags c=true
  · obtain ⟨s,hs⟩ := (flat.terminalFlags_eq c).mp ht
    rw [←hs,roundedForestHeight_zero source _ (terminal s) (hz s)]
    linarith
  · have htf : flat.terminalFlags c=false := Bool.eq_false_iff.mpr ht
    cases hi : source.classes c with
    | none=>rw [roundedForestHeight_of_none source _ c hi];linarith
    | some i=>
      obtain ⟨hib,_,_⟩ := source.class_sound (source.source.height_nonnegative hn) c i hi
      cases hj : source.classes C with
      | none=>rw [roundedForestHeight_of_none source _ C hj] at hC;exact False.elim (lt_irrefl _ hC)
      | some j=>
        obtain ⟨hjb,_,_⟩ := source.class_sound (source.source.height_nonnegative hn) C j hj
        exact flattenedForestHeight_parent_gap source hn terminal flat c C hc htf ⟨i,hib⟩ ⟨j,hjb⟩ hi hj

 theorem flattened_child_raw_strict {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀r∈source.source.records,0≤r.2.2)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hz : ∀s,source.source.merges.height (terminal s)=0)
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (c C : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hc : flat.rewired.forest.parent c=some C)
    (hC : 0<roundedForestHeight source (source.source.height_nonnegative hn) C)
    (s t : Fin states) (hs : flat.rewired.forest.IsAncestor c (terminal s))
    (ht : flat.rewired.forest.IsAncestor c (terminal t)) :
    forestBottleneckValue source.source.forest source.source.merges.height terminal s t<
      (roundedForestHeight source (source.source.height_nonnegative hn) C:WithTop ℝ) := by
  cases hlca : flat.rewired.forest.lca (terminal s) (terminal t) with
  | none=>
    exact False.elim ((flat.rewired.forest.lca_eq_none_iff _ _).mp hlca
      ((flat.rewired.forest.sameComponent_iff_exists_common _ _).mpr ⟨c,hs,ht⟩))
  | some L=>
    have hancestor := flat.rewired.forest.lca_isAncestor_of_common hlca hs ht
    have hmono := forestHeight_ancestor flat.rewired.forest
      (roundedForestHeight source (source.source.height_nonnegative hn))
      (fun u p hp=>flattenedForestHeight_parent source hn terminal flat u p hp) c L hancestor
    have hgap := flattened_child_height_gap source hn terminal hz flat c C hc hC
    exact flattened_lca_raw_upper_strict source _ terminal flat s t L hlca _ hC (by linarith)

end SSSP.Local
