import SSSP.Local.ForestClassFlattening
import SSSP.Local.RoundedForestHeights
import SSSP.Local.RecordedForestHeightOrder

/-! Actual flattened rounded heights are monotone. Positive nonterminal
parent edges cross grid classes and therefore increase by a factor of two. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem flattenedForestHeight_parent {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀r∈source.source.records,0≤r.2.2)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (u p : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hp : flat.rewired.forest.parent u=some p) :
    roundedForestHeight source (source.source.height_nonnegative hn) u≤
      roundedForestHeight source (source.source.height_nonnegative hn) p := by
  have hs := KeptForest.rewiredParent_spec source.source.forest flat.keep u p
    ((flat.rewired.parent_eq u).symm.trans hp)
  exact roundedForestHeight_mono source _ u p (source.source.height_ancestor hn p u hs.2.2.1)

 theorem flattenedForestHeight_parent_gap {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀r∈source.source.records,0≤r.2.2)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (u p : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hp : flat.rewired.forest.parent u=some p) (ht : flat.terminalFlags u=false)
    (i j : Fin source.grid.len) (hi : source.classes u=some i.val) (hj : source.classes p=some j.val) :
    2*roundedForestHeight source (source.source.height_nonnegative hn) u≤
      roundedForestHeight source (source.source.height_nonnegative hn) p := by
  have hs := KeptForest.rewiredParent_spec source.source.forest flat.keep u p
    ((flat.rewired.parent_eq u).symm.trans hp)
  have hheight := source.source.height_ancestor hn p u hs.2.2.1
  obtain ⟨hib,hilo,hihi⟩ := source.class_sound (source.source.height_nonnegative hn) u i.val hi
  obtain ⟨hjb,hjlo,hjhi⟩ := source.class_sound (source.source.height_nonnegative hn) p j.val hj
  have hle : i.val≤j.val := source.grid.class_mono hilo hihi hjlo hjhi hheight
  have hne : i.val≠j.val := by
    intro he
    exact flat.nonterminal_parent_class_ne u p ht hp (hi.trans ((congrArg some he).trans hj.symm))
  have hlt : i.val<j.val := by omega
  rw [roundedForestHeight_of_class source _ u i hi,roundedForestHeight_of_class source _ p j hj]
  exact source.grid.base_strictMono hlt

end SSSP.Local
