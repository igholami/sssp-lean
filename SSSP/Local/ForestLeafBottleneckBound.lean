import SSSP.Local.RecordedForestHeightOrder
import SSSP.Primitives.TerminalParentLCA

/-! A leaf whose every first parent is above a boundary cannot join another
terminal below that boundary. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

theorem forestBottleneck_gt_of_leaf_parents {k s : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin s→Fin k)
    (monotone : ∀u p,F.parent u=some p → height u≤height p)
    (u v : Fin s) (hne : leaf u≠leaf v)
    (terminal : ∀q,F.parent q≠some (leaf u)) (H : ℝ)
    (above : ∀p,F.parent (leaf u)=some p → H<height p) :
    (H : WithTop ℝ)<forestBottleneckValue F height leaf u v := by
  cases hc : F.lca (leaf u) (leaf v) with
  | none => simp only [forestBottleneckValue,hc];exact WithTop.coe_lt_top _
  | some C =>
    have ha := F.lca_is_common_ancestor hc
    have hC : C≠leaf u := by
      intro he
      rw [he] at ha
      exact hne (leaf_ancestor_eq F terminal ha.2)
    cases hp : F.parent (leaf u) with
    | none =>
      have hz := F.depth_root _ hp
      have he : C=leaf u := F.isAncestor_of_eq_depth ha.1 (F.isAncestor_refl _) (by have hh:=ha.1.1;omega)
      exact False.elim (hC he)
    | some p =>
      have hCp := F.isAncestor_of_parent_ne hp ha.1 hC
      have hh := forestHeight_ancestor F height monotone C p hCp
      have hlt := (above p hp).trans_le hh
      simpa only [forestBottleneckValue,hc] using (WithTop.coe_lt_coe.mpr hlt)

end SSSP.Local
