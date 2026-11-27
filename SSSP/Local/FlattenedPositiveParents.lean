import SSSP.Local.FlattenedForestHeightOrder
import SSSP.Primitives.TerminalForestPruningSemantics

/-! Every parent reached by an actual flattened edge has positive raw and grid
height. Zero unused allocation slots cannot be internal parent targets. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem flattenedForestHeight_parent_positive {n states : ℕ} (source : GriddedJoinForest n)
    (hn : ∀r∈source.source.records,0<r.2.2)
    (terminal : Fin states→Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (flat : ClassFlattenedForest source.source.forest terminal source.classes)
    (u p : Fin (n+(sortLocalJoinRecords source.source.records).val.length))
    (hp : flat.rewired.forest.parent u=some p) :
    0<roundedForestHeight source (source.source.height_nonnegative (fun r hr=>le_of_lt (hn r hr))) p := by
  have hs := KeptForest.rewiredParent_spec source.source.forest flat.keep u p
    ((flat.rewired.parent_eq u).symm.trans hp)
  have hne : u≠p := by intro he;subst p;have hh:=hs.2.2.2;omega
  obtain ⟨child,hchild,_⟩ := TerminalForestPruning.descendant_child source.source.forest p u hs.2.2.1 hne
  exact (roundedForestHeight_bounds source _ p (source.source.parent_height_positive hn child p hchild)).1
end SSSP.Local
