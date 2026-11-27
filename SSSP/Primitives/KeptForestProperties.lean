import SSSP.Primitives.KeptForestConstruction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.KeptForest
open scoped Classical

theorem ancestor_id_le {rawK : ℕ} (F : RootedForest rawK)
    (hincreasing : ∀v p,F.parent v=some p→v.val<p.val)
    (a v : Fin rawK) (ha : F.IsAncestor a v) : v.val≤a.val := by
  by_cases he : a=v
  · subst a;exact le_rfl
  · cases hp : F.parent v with
    | none=>
        have hz:=F.depth_root v hp
        have heq : a=v:=F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) (by have hh:=ha.1;omega)
        exact False.elim (he heq)
    | some p=>
        have hpa:=F.isAncestor_of_parent_ne hp ha he
        have ih:=ancestor_id_le F hincreasing a p hpa
        exact (Nat.le_of_lt (hincreasing v p hp)).trans ih
termination_by F.depth v
decreasing_by have hd:=F.depth_parent v p hp;omega

theorem ancestor_id_strict {rawK : ℕ} (F : RootedForest rawK)
    (hincreasing : ∀v p,F.parent v=some p→v.val<p.val)
    (a v : Fin rawK) (ha : F.IsAncestor a v) (hne : a≠v) : v.val<a.val := by
  cases hp : F.parent v with
  | none=>
      have hz:=F.depth_root v hp
      have heq : a=v:=F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) (by have hh:=ha.1;omega)
      exact False.elim (hne heq)
  | some p=>
      exact (hincreasing v p hp).trans_le (ancestor_id_le F hincreasing a p
        (F.isAncestor_of_parent_ne hp ha hne))

namespace ComputedKeptForest
variable {rawK : ℕ} {F : RootedForest rawK} {keep : Fin rawK→Bool} (data : ComputedKeptForest F keep)

theorem parent_increasing (hincreasing : ∀v p,F.parent v=some p→v.val<p.val) :
    ∀v p,data.forest.parent v=some p→v.val<p.val := by
  intro v p hp
  have hs:=rewiredParent_spec F keep v p ((data.parent_eq v).symm.trans hp)
  have hne : p≠v:=by intro he;have hd:=hs.2.2.2;subst p;omega
  exact ancestor_id_strict F hincreasing p v hs.2.2.1 hne

theorem leaf_preserved (leaf : Fin rawK) (hleaf : ∀c,F.parent c≠some leaf) :
    ∀c,data.forest.parent c≠some leaf := by
  intro c hp
  have hs:=rewiredParent_spec F keep c leaf ((data.parent_eq c).symm.trans hp)
  have hne : c≠leaf:=by intro he;have hd:=hs.2.2.2;subst c;omega
  obtain ⟨child,hparent,_⟩:=TerminalForestPruning.descendant_child F leaf c hs.2.2.1 hne
  exact hleaf child hparent

theorem discarded_parent (v : Fin rawK) (hv : keep v=false) : data.forest.parent v=none := by
  rw [data.parent_eq]
  simp only [rewiredParent,hv,Bool.false_eq_true,↓reduceIte]

theorem discarded_depth (v : Fin rawK) (hv : keep v=false) : data.forest.depth v=0 := by
  rw [data.depth_eq]
  simp only [rewiredDepth,hv,Bool.false_eq_true,↓reduceIte]
end ComputedKeptForest
end SSSP.Primitives.KeptForest
