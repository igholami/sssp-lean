import SSSP.Primitives.TerminalForestPruningProperties
import SSSP.Local.RecordedForestHeightOrder

/-! Source ancestry and height order of the actual densely packed terminal
forest. All stored parent/depth/height arrays come from the pruning computation. -/
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
open scoped Classical
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states → Fin rawK}
  {rawHeight : Fin rawK → ℝ} (data : TerminalPrunedForest F terminal rawHeight)

 theorem ancestor_raw_iff (a v : Fin data.size) :
    data.forest.IsAncestor a v ↔ F.IsAncestor (data.embed a) (data.embed v) := by
  have he := data.rewired.forest.isAncestor_embed_iff data.forest data.embed data.embed_injective
    (fun i=>(data.parent_embed i).symm) (fun i=>(data.depth_embed i).symm) a v
  rw [he,data.rewired.ancestor _ _ (data.packing.embed_retained v)]
  exact and_iff_left (data.packing.embed_retained a)

 theorem terminal_ancestor_raw_iff (a : Fin data.size) (s : Fin states) :
    data.forest.IsAncestor a (data.terminalLeaf s) ↔ F.IsAncestor (data.embed a) (terminal s) := by
  rw [data.ancestor_raw_iff,data.embed_terminalLeaf]

 theorem height_ancestor
    (hm : ∀u p,F.parent u=some p → rawHeight u≤rawHeight p)
    (a v : Fin data.size) (ha : data.forest.IsAncestor a v) : data.height v≤data.height a := by
  rw [data.height_eq,data.height_eq]
  exact SSSP.Local.forestHeight_ancestor F rawHeight hm _ _ ((data.ancestor_raw_iff a v).mp ha)

 theorem height_parent
    (hm : ∀u p,F.parent u=some p → rawHeight u≤rawHeight p)
    (v p : Fin data.size) (hp : data.forest.parent v=some p) : data.height v≤data.height p :=
  data.height_ancestor hm p v (data.forest.isAncestor_parent hp)

 theorem height_parent_gap
    (hm : ∀u p,F.parent u=some p → rawHeight u≤rawHeight p)
    (hgap : ∀u p,F.parent u=some p → 2*rawHeight u≤rawHeight p)
    (v p : Fin data.size) (hp : data.forest.parent v=some p) : 2*data.height v≤data.height p := by
  have ha := (data.ancestor_raw_iff p v).mp (data.forest.isAncestor_parent hp)
  have hne : data.embed p≠data.embed v := by
    intro he
    have hd := data.forest.depth_parent v p hp
    have hpv := data.embed_injective he
    subst p
    omega
  cases hq : F.parent (data.embed v) with
  | none=>
    have hz := F.depth_root _ hq
    have he : data.embed p=data.embed v := F.isAncestor_of_eq_depth ha (F.isAncestor_refl _) (by have hh:=ha.1;omega)
    exact False.elim (hne he)
  | some q=>
    have hpq := F.isAncestor_of_parent_ne hq ha hne
    have hheight := SSSP.Local.forestHeight_ancestor F rawHeight hm _ _ hpq
    rw [data.height_eq,data.height_eq]
    exact (hgap _ q hq).trans hheight

 theorem parent_height_positive
    (hpositive : ∀u p,F.parent u=some p → 0<rawHeight p)
    (v p : Fin data.size) (hp : data.forest.parent v=some p) : 0<data.height p := by
  have ha := (data.ancestor_raw_iff p v).mp (data.forest.isAncestor_parent hp)
  have hne : data.embed v≠data.embed p := by
    intro he
    have hd := data.forest.depth_parent v p hp
    have hvp := data.embed_injective he
    subst p
    omega
  obtain ⟨child,hchild,_⟩ := descendant_child F _ _ ha hne
  rw [data.height_eq]
  exact hpositive child _ hchild
end SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
