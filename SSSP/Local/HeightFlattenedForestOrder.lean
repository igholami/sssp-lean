import SSSP.Primitives.ForestHeightFlattening
import SSSP.Local.TerminalPrunedHeightOrder

/-! Real-height suppression gives strict increases above nonterminal nodes.
These proofs apply to any actual grouped forest with monotone parent heights. -/
set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

namespace HeightFlattenedForest
variable {rawK states : ℕ} {raw : RootedForest rawK}
  {terminal : Fin states → Fin rawK} {height : Fin rawK → ℝ}
  (flat : HeightFlattenedForest raw terminal height)

 theorem height_parent (hm : ∀u p,raw.parent u=some p → height u≤height p)
    (u p : Fin rawK) (hp : flat.rewired.forest.parent u=some p) : height u≤height p := by
  have hs := KeptForest.rewiredParent_spec raw flat.keep u p ((flat.rewired.parent_eq u).symm.trans hp)
  exact SSSP.Local.forestHeight_ancestor raw height hm p u hs.2.2.1

 theorem nonterminal_height_parent_lt (hm : ∀u p,raw.parent u=some p → height u≤height p)
    (u p : Fin rawK) (hp : flat.rewired.forest.parent u=some p)
    (ht : flat.terminalFlags u=false) : height u<height p :=
  lt_of_le_of_ne (flat.height_parent hm u p hp) (flat.nonterminal_parent_height_ne u p ht hp)

 theorem parent_height_positive (hpositive : ∀u p,raw.parent u=some p → 0<height p)
    (u p : Fin rawK) (hp : flat.rewired.forest.parent u=some p) : 0<height p := by
  have hs := KeptForest.rewiredParent_spec raw flat.keep u p ((flat.rewired.parent_eq u).symm.trans hp)
  have hne : u≠p := by intro he;subst p;have h:=hs.2.2.2;omega
  obtain ⟨child,hchild,_⟩ := TerminalForestPruning.descendant_child raw p u hs.2.2.1 hne
  exact hpositive child p hchild

end HeightFlattenedForest

namespace TerminalForestPruning.TerminalPrunedForest
variable {rawK states : ℕ} {raw : RootedForest rawK}
  {terminal : Fin states → Fin rawK} {height : Fin rawK → ℝ}
  {flat : HeightFlattenedForest raw terminal height}
  (data : TerminalPrunedForest flat.rewired.forest terminal height)

 theorem flattened_nonterminal_height_parent_lt
    (hm : ∀u p,raw.parent u=some p → height u≤height p)
    (v p : Fin data.size) (hp : data.forest.parent v=some p)
    (hn : ∀s,data.terminalLeaf s≠v) : data.height v<data.height p := by
  have hflag : flat.terminalFlags (data.embed v)=false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨s,hs⟩ := (flat.terminalFlags_eq _).mp ht
    have he : data.embed (data.terminalLeaf s)=data.embed v := (data.embed_terminalLeaf s).trans hs
    exact hn s (data.embed_injective he)
  have ha := (data.ancestor_raw_iff p v).mp (data.forest.isAncestor_parent hp)
  have hne : data.embed p≠data.embed v := by
    intro he
    have h := data.forest.depth_parent v p hp
    have hpv := data.embed_injective he
    subst p
    omega
  cases hq : flat.rewired.forest.parent (data.embed v) with
  | none =>
    have hz := flat.rewired.forest.depth_root _ hq
    have he := flat.rewired.forest.isAncestor_of_eq_depth ha (flat.rewired.forest.isAncestor_refl _) (by
      have hh:=ha.1;omega)
    exact False.elim (hne he)
  | some q =>
    have hpq := flat.rewired.forest.isAncestor_of_parent_ne hq ha hne
    have hheight := SSSP.Local.forestHeight_ancestor flat.rewired.forest height (flat.height_parent hm) _ _ hpq
    rw [data.height_eq,data.height_eq]
    exact (flat.nonterminal_height_parent_lt hm _ q hq hflag).trans_le hheight

 theorem flattened_height_parent_lt
    (hm : ∀u p,raw.parent u=some p → height u≤height p)
    (hz : ∀s,height (terminal s)=0)
    (hpositive : ∀u p,raw.parent u=some p → 0<height p)
    (v p : Fin data.size) (hp : data.forest.parent v=some p) : data.height v<data.height p := by
  by_cases ht : ∃s,data.terminalLeaf s=v
  · obtain ⟨s,hs⟩ := ht
    have hv : data.height v=0 := by
      rw [←hs,data.height_eq]
      change height (data.embed (data.terminalLeaf s))=0
      rw [data.embed_terminalLeaf]
      exact hz s
    rw [hv]
    exact data.parent_height_positive (flat.parent_height_positive hpositive) v p hp
  · exact data.flattened_nonterminal_height_parent_lt hm v p hp (by simpa only [not_exists] using ht)

end TerminalForestPruning.TerminalPrunedForest
end SSSP.Primitives
