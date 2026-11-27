import SSSP.Local.SmallStoredLinks
import SSSP.Local.SmallStoredOrders
import SSSP.Primitives.ForestInternalFlags
import SSSP.Primitives.TreeRootArrayConstruction

/-! The bounded branch assembles its actual dense forest and physical links.
Bidirected SCCs exclude every light interchild edge, so copied zero ranks suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Local.SmallStoredForest
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} (output : SmallStoredForest G)
  (D : StateGraph G.toMultigraph) (hgraph : D=singleCopyStateGraph G)

 theorem no_light_for_graph (C c1 c2 : Fin output.result.size) (e : Fin D.M)
    (hp1 : output.result.forest.parent c1=some C) (hp2 : output.result.forest.parent c2=some C) (hne : c1≠c2)
    (hs : output.result.forest.IsAncestor c1 (output.leafForGraph D hgraph (D.src e)))
    (ht : output.result.forest.IsAncestor c2 (output.leafForGraph D hgraph (D.dst e)))
    (hlight : D.len e<output.result.height C) : False := by
  cases hgraph
  exact output.no_light_interchild C c1 c2 e hp1 hp2 hne hs ht hlight

noncomputable def assembleSmallStoredHierarchy :
    Comp {H : OrderedHierarchy D // H.c0=2 ∧
      (∀r a : Fin H.K,H.parent r=none → H.isAnc a r → a=r) ∧ H.K≤2*G.n} :=
  Comp.bindWith (buildStoredComponentRoots output.result.forest) fun roots hroots=>
  Comp.bind (buildForestInternalFlags (output.leafForGraph D hgraph)) fun internal=>
  Comp.bind (Comp.emitN .arrayWrite output.result.size (fun _ : Fin output.result.size=>0)) fun ranks=>by
    let links:=buildPhysicalArcLinks D
    let F:=output.result.forest
    have hnative : ∀C,internal.val C=true→∀s,output.result.terminalLeaf s≠C := by
      intro C hi s
      have hh:=(internal.property C).mp hi ((storedSingleStateIndex D hgraph).symm s)
      simpa only [leafForGraph,Equiv.apply_symm_apply] using hh
    have hinj : Function.Injective (output.leafForGraph D hgraph) :=
      (output.result.terminalLeaf_injective output.terminal_injective).comp (storedSingleStateIndex D hgraph).injective
    have hleaf : ∀s u,F.parent u≠some (output.leafForGraph D hgraph s) := fun s u=>
      output.result.terminal_is_leaf (output.flattened.terminal_leaf_preserved output.terminal_is_leaf)
        (storedSingleStateIndex D hgraph s) u
    have hdegree : ∀C,internal.val C=true→2≤(Finset.univ.filter fun c=>F.parent c=some C).card := by
      intro C hi
      have he : (children F C).toFinset=Finset.univ.filter (fun c=>F.parent c=some C) := by
        ext c
        simp only [List.mem_toFinset,mem_children_iff,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [←he,List.toFinset_card_of_nodup (children_nodup F C)]
      exact output.result.nonterminal_children C (hnative C hi)
    have hanc : ∀u p,F.parent u=some p→∀a,F.IsAncestor a u ↔ a=u ∨ F.IsAncestor a p := by
      intro u p hp a
      constructor
      · intro ha
        by_cases he : a=u
        · exact Or.inl he
        · exact Or.inr (F.isAncestor_of_parent_ne hp ha he)
      · rintro (he|ha)
        · subst a;exact F.isAncestor_refl u
        · exact F.isAncestor_trans ha (F.isAncestor_parent hp)
    let H : OrderedHierarchy D := {
      K:=output.result.size
      parent:=F.parent
      depth:=F.depth
      depth_root:=F.depth_root
      depth_child:=F.depth_parent
      leaf:=output.leafForGraph D hgraph
      leaf_inj:=hinj
      leaf_is_leaf:=hleaf
      isInternal:=internal.val
      isInternal_iff:=fun u=>by
        constructor
        · intro hi hrange
          obtain ⟨s,hs⟩ := hrange
          exact (internal.property u).mp hi s hs
        · intro hnot
          exact (internal.property u).mpr (fun s hs=>hnot ⟨s,hs⟩)
      internal_deg_ge_two:=hdegree
      height:=output.result.height
      height_pos:=fun C hi=>output.nonterminal_positive C (hnative C hi)
      height_mono:=fun u p _ hp=>output.height_parent u p hp
      c0:=2
      c0_ge_one:=by norm_num
      links:=links.val
      rootRank:=ranks
      childRank:=fun _=>ranks
      isAnc:=F.IsAncestor
      isAnc_refl:=F.isAncestor_refl
      isAnc_parent:=hanc
      rootOf:=roots
      rootOf_isRoot:=fun v=>by
        rw [hroots,buildStoredComponentRoots_correct];exact F.parent_rootOf v
      rootOf_anc:=fun v=>by
        rw [hroots,buildStoredComponentRoots_correct];exact F.isAncestor_rootOf v
      root_acyclic:=by
        intro e hne
        apply False.elim
        apply hne
        rw [hroots,buildStoredComponentRoots_correct]
        exact output.terminal_sameComponent _ _
      light_acyclic:=fun C c1 c2 e _ hp1 hp2 hne hs ht hlight=>False.elim
        (output.no_light_for_graph D hgraph C c1 c2 e hp1 hp2 hne hs ht hlight)
      children_connected:=fun C hi c1 c2 hp1 hp2=>output.physical_children_connected D hgraph C (hnative C hi) c1 c2 hp1 hp2 }
    have hroot : ∀r a : Fin H.K,H.parent r=none → H.isAnc a r → a=r := by
      intro r a hr ha
      have hd:=F.depth_root r hr
      exact F.isAncestor_of_eq_depth ha (F.isAncestor_refl r) (by have hh:=ha.1;omega)
    exact ⟨⟨H,rfl,hroot,output.result.size_le⟩,links.trace⟩

 theorem assembleSmallStoredHierarchy_cost :
    (output.assembleSmallStoredHierarchy D hgraph).cost≤31*output.result.size+2*D.N+6*D.M+1 := by
  have hr := buildStoredComponentRoots_cost output.result.forest
  change (buildStoredComponentRoots output.result.forest).cost≤26*output.result.size+1 at hr
  simp only [assembleSmallStoredHierarchy,Comp.bindWith_cost,Comp.bind_cost',buildForestInternalFlags_cost,Comp.emitN_cost,Comp.emitN_val]
  change (buildStoredComponentRoots output.result.forest).cost+
    (4*output.result.size+2*D.N+(output.result.size+(buildPhysicalArcLinks D).cost))≤_
  rw [buildPhysicalArcLinks_cost]
  omega
end SSSP.Local.SmallStoredForest
