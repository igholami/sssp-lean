import SSSP.Primitives.TerminalParentLCA
import SSSP.Primitives.KruskalThresholdStep
import SSSP.Local.RecordedForestHeightOrder

/-! A finite nontrivial leaf query bounds its actual first parent. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

 theorem leaf_parent_height_le_query_ne {n k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin n→Fin k)
    (is_leaf : ∀s u,F.parent u≠some (leaf s))
    (monotone : ∀u p,F.parent u=some p →height u≤height p)
    (u v : Fin n) (hne : leaf u≠leaf v) (H : ℝ)
    (hquery : forestBottleneckValue F height leaf u v≤(H : WithTop ℝ)) :
    ∃parent,F.parent (leaf u)=some parent ∧height parent≤H := by
  cases hlca : F.lca (leaf u) (leaf v) with
  | none =>simp only [forestBottleneckValue,hlca] at hquery;simp at hquery
  | some w =>
    have hw := F.lca_is_common_ancestor hlca
    have hheight : height w≤H := by simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hquery
    have hneW : w≠leaf u := by
      intro he
      rw [he] at hw
      exact hne (leaf_ancestor_eq F (is_leaf u) hw.2)
    cases hp : F.parent (leaf u) with
    | none =>
      have hz := F.depth_root (leaf u) hp
      have he : w=leaf u := F.isAncestor_of_eq_depth hw.1 (F.isAncestor_refl _) (by have hh:=hw.1.1;omega)
      exact False.elim (hneW he)
    | some parent =>
      have ha := F.isAncestor_of_parent_ne hp hw.1 hneW
      exact ⟨parent,rfl,(forestHeight_ancestor F height monotone w parent ha).trans hheight⟩

 theorem leaf_parent_height_le_query {n k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin n→Fin k)
    (injective : Function.Injective leaf) (is_leaf : ∀s u,F.parent u≠some (leaf s))
    (monotone : ∀u p,F.parent u=some p →height u≤height p)
    (u v : Fin n) (hne : u≠v) (H : ℝ)
    (hquery : forestBottleneckValue F height leaf u v≤(H : WithTop ℝ)) :
    ∃parent,F.parent (leaf u)=some parent ∧height parent≤H :=
  leaf_parent_height_le_query_ne F height leaf is_leaf monotone u v
    (fun he =>hne (injective he)) H hquery

 theorem bottleneck_le_of_common_ancestor {n k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin n→Fin k)
    (monotone : ∀u p,F.parent u=some p →height u≤height p)
    (root : Fin k) (u v : Fin n)
    (hu : F.IsAncestor root (leaf u)) (hv : F.IsAncestor root (leaf v)) :
    forestBottleneckValue F height leaf u v≤(height root : WithTop ℝ) := by
  have hconn := (F.sameComponent_iff_exists_common _ _).mpr ⟨root,hu,hv⟩
  cases hlca : F.lca (leaf u) (leaf v) with
  | none =>exact False.elim ((F.lca_eq_none_iff _ _).mp hlca hconn)
  | some w =>
    have hw := F.lca_isAncestor_of_common hlca hu hv
    have hh := forestHeight_ancestor F height monotone root w hw
    simpa only [forestBottleneckValue,hlca,WithTop.coe_le_coe] using hh

 theorem sameComponent_of_bottleneck_le {n k : ℕ} (F : RootedForest k)
    (height : Fin k→ℝ) (leaf : Fin n→Fin k) (u v : Fin n) (H : ℝ)
    (hq : forestBottleneckValue F height leaf u v≤(H : WithTop ℝ)) :
    F.sameComponent (leaf u) (leaf v) := by
  cases hlca : F.lca (leaf u) (leaf v) with
  | none =>simp only [forestBottleneckValue,hlca] at hq;simp at hq
  | some w =>exact (F.sameComponent_iff_exists_common _ _).mpr ⟨w,(F.lca_is_common_ancestor hlca).1,(F.lca_is_common_ancestor hlca).2⟩

end SSSP.Local
