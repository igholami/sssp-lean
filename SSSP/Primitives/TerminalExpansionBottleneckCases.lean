import SSSP.Primitives.TerminalForestExpansion
import SSSP.Primitives.ForestLeafExpansionProperties

/-! Exact inner-component bottlenecks of the implemented graft. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {n k s : ℕ} {base : RootedForest n} {inner : RootedForest k}
    {baseHeight : Fin n→ℝ} {innerHeight : Fin k→ℝ}
    {terminal : Fin s→Fin k} {label : Fin s→Fin n}
    (out : TerminalForestExpansion base inner baseHeight innerHeight terminal label)
    (hroots : ∀u v,inner.parent u=none →inner.parent v=none →
      out.labels.owner u=out.labels.owner v →u=v)
    (hleaf : ∀r q,base.parent q≠some (out.labels.owner r))

include hroots hleaf in
 theorem TerminalForestExpansion.bottleneck_inner {u v : Fin s}
    (hconnected : inner.sameComponent (terminal u) (terminal v)) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v=
      forestBottleneckValue inner innerHeight terminal u v := by
  have hex : ∃w,inner.lca (terminal u) (terminal v)=some w := by
    cases hw : inner.lca (terminal u) (terminal v) with
    | none => exact False.elim ((inner.lca_eq_none_iff _ _).mp hw hconnected)
    | some w => exact ⟨w,rfl⟩
  obtain ⟨w,hw⟩ := hex
  rw [out.bottleneck]
  unfold forestBottleneckValue
  rw [out.forest_eq,out.leaf_eq u,out.leaf_eq v,
    ForestLeafExpansion.lca_image_some base inner out.labels.owner
      (fun v p hp =>(out.labels.parent v p hp).symm) hroots hleaf hw,hw]
  change (out.height (expandedLocalImage inner out.labels.owner w) : WithTop ℝ)=(innerHeight w : WithTop ℝ)
  rw [out.height_eq,buildExpansionHeights_local inner out.labels.owner innerHeight hroots]

private theorem expansion_leaf_ancestor_eq {q : ℕ} (F : RootedForest q) (leaf : Fin q)
    (h : ∀v,F.parent v≠some leaf) {v : Fin q} (ha : F.IsAncestor leaf v) : leaf=v := by
  by_contra hne
  have hd : F.depth leaf+1≤F.depth v := by
    have hh := ha.1
    have hneq : F.depth leaf≠F.depth v := fun he =>
      hne (F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) he)
    omega
  let child := F.ancestorAt v (F.depth leaf+1)
  have hc : F.IsAncestor child v := F.isAncestor_ancestorAt hd
  have hdc : F.depth child=F.depth leaf+1 := F.depth_ancestorAt hd
  cases hp : F.parent child with
  | none => have := F.depth_root child hp;omega
  | some parent =>
    have hdp := F.depth_parent child parent hp
    have hpa := F.isAncestor_trans (F.isAncestor_parent hp) hc
    have he : parent=leaf := F.isAncestor_of_eq_depth hpa ha (by omega)
    exact h child (he ▸ hp)

include hroots hleaf in
 theorem TerminalForestExpansion.bottleneck_cross {u v : Fin s}
    (hdisconnected : inner.lca (terminal u) (terminal v)=none)
    (hdistinct : label u≠label v) :
    forestBottleneckValue out.result.forest out.result.height out.result.terminalLeaf u v=
      forestBottleneckValue base baseHeight label u v := by
  have hou := out.labels.descendant (terminal u) u (inner.isAncestor_refl _)
  have hov := out.labels.descendant (terminal v) v (inner.isAncestor_refl _)
  rw [out.bottleneck]
  unfold forestBottleneckValue
  rw [out.forest_eq,out.leaf_eq u,out.leaf_eq v,
    ForestLeafExpansion.lca_image_none base inner out.labels.owner
      (fun v p hp =>(out.labels.parent v p hp).symm) hroots hleaf hdisconnected,hou,hov]
  cases hw : base.lca (label u) (label v) with
  | none => rfl
  | some w =>
    simp only [Option.map_some]
    have havoid : ∀r,out.labels.owner r≠w := by
      intro r hr
      have hc := base.lca_is_common_ancestor hw
      have hu : w=label u := expansion_leaf_ancestor_eq base w (by rw [←hr];exact hleaf r) hc.1
      have hv : w=label v := expansion_leaf_ancestor_eq base w (by rw [←hr];exact hleaf r) hc.2
      exact hdistinct (hu.symm.trans hv)
    rw [out.height_eq]
    simp only [buildExpansionHeights,Comp.bind_val',buildDependentTable_val,readExpansionHeight_base]
    rw [scanExpansionRootHeights_untouched inner out.labels.owner innerHeight _ baseHeight w
      (fun r _ _ =>havoid r)]

end SSSP.Primitives
