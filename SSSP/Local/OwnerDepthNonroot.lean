import SSSP.Local.RetainedMSTSelectionInput

/-! A higher-depth cursor distinct from its peer cannot be the tree root.
This ordinary rooted-tree fact validates actual parent-edge/cursor reads. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

 theorem rootedDepth_nonroot_of_ge (T : SpanningTree G) (root x y : Fin G.n)
    (different : x≠y) (higher : (rootedOfTree T root).depth y≤(rootedOfTree T root).depth x) : x≠root :=by
  intro rootEq
  have rootParent : (rootedOfTree T root).parent root=none:=(treeParent_eq_none_iff T root root).mpr rfl
  have rootDepth:=(rootedOfTree T root).depth_root root rootParent
  have yDepth : (rootedOfTree T root).depth y=0 :=by rw [rootEq,rootDepth] at higher;omega
  have yParent : (rootedOfTree T root).parent y=none :=by
    cases parent : (rootedOfTree T root).parent y with
    | none=>rfl
    | some p=>have depth:=(rootedOfTree T root).depth_parent y p parent;omega
  have yEq : y=root:=(treeParent_eq_none_iff T root y).mp yParent
  exact different (rootEq.trans yEq.symm)

end SSSP.Local
