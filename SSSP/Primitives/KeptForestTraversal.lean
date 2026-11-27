import SSSP.Primitives.KeptForestNodeConstruction
import SSSP.Primitives.TerminalForestPruningCoverage
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.KeptForest
open SSSP.Model
open scoped Classical

abbrev RewiredCache {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool) :=
  (v : Fin rawK)→Option (RewiredNodeInfo F keep v)

theorem childInherited_eq {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (v : Fin rawK) (current : RewiredNodeInfo F keep v)
    (child : {c : Fin rawK // c∈children F v}) :
    current.nearest=parentDescriptor F keep child.val := by
  have hp:=(mem_children_iff F v child.val).mp child.property
  have he:=congrArg (fun parent : Option (Fin rawK)=>parent.bind (nearestDescriptor F keep)) hp
  have he' : parentDescriptor F keep child.val=nearestDescriptor F keep v := he
  exact current.nearest_eq.trans he'.symm

noncomputable def keptChildStep {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (v : Fin rawK) (current : RewiredNodeInfo F keep v)
    (visit : (child : {c : Fin rawK // c∈children F v})→
      (inherited : Option (Fin rawK×ℕ))→(inherited=parentDescriptor F keep child.val)→
      RewiredCache F keep→Comp (RewiredNodeInfo F keep child.val × RewiredCache F keep))
    (out : RewiredCache F keep) (child : {c : Fin rawK // c∈children F v}) : Comp (RewiredCache F keep) :=
  let loaded:=Comp.emit .arrayRead child
  let inherited:=Comp.emitN .arrayRead 3 current.nearest
  have hparent : inherited.val=parentDescriptor F keep loaded.val.val :=
    childInherited_eq F keep v current loaded.val
  let run:=visit loaded.val inherited.val hparent out
  {val:=run.val.2,trace:=loaded.trace++inherited.trace++run.trace}

theorem keptChildStep_val {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (v : Fin rawK) (current : RewiredNodeInfo F keep v)
    (visit : (child : {c : Fin rawK // c∈children F v})→
      (inherited : Option (Fin rawK×ℕ))→(inherited=parentDescriptor F keep child.val)→
      RewiredCache F keep→Comp (RewiredNodeInfo F keep child.val × RewiredCache F keep))
    (out : RewiredCache F keep) (child : {c : Fin rawK // c∈children F v}) :
    (keptChildStep F keep v current visit out child).val=
      (visit child current.nearest (childInherited_eq F keep v current child) out).val.2 := rfl

theorem keptChildStep_cost {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (v : Fin rawK) (current : RewiredNodeInfo F keep v)
    (visit : (child : {c : Fin rawK // c∈children F v})→
      (inherited : Option (Fin rawK×ℕ))→(inherited=parentDescriptor F keep child.val)→
      RewiredCache F keep→Comp (RewiredNodeInfo F keep child.val × RewiredCache F keep))
    (out : RewiredCache F keep) (child : {c : Fin rawK // c∈children F v}) :
    (keptChildStep F keep v current visit out child).cost=
      (visit child current.nearest (childInherited_eq F keep v current child) out).cost+4 := by
  simp only [keptChildStep,Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,
    List.length_nil,List.length_replicate]
  change 1+3+(visit child current.nearest (childInherited_eq F keep v current child) out).cost=
    (visit child current.nearest (childInherited_eq F keep v current child) out).cost+4
  omega

/-- Actual top-down inherited-ID/depth propagation over retained child arrays.
Each child reads the descriptor stored by its parent; discarded nodes propagate
that descriptor and store parent-none/depth-zero for the raw-ID output forest. -/
noncomputable def visitKeptNode {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (input : OrderedTreeInput F) (v : Fin rawK) (inherited : Option (Fin rawK×ℕ))
    (hinherited : inherited=parentDescriptor F keep v) (out : RewiredCache F keep) :
    Comp (RewiredNodeInfo F keep v × RewiredCache F keep) :=
  let node:=makeRewiredNode F keep v inherited hinherited
  let cached:=Comp.emit .arrayWrite (Function.update out v (some node.val))
  let children:=TerminalForestPruning.readPruningChildren F input v
  let visitor:=fun (child : {c : Fin rawK // c∈SSSP.Primitives.children F v}) incoming hincoming cache=>
    visitKeptNode F keep input child.val incoming hincoming cache
  let run:=Comp.foldlM (keptChildStep F keep v node.val visitor) cached.val children.val.val
  {val:=(node.val,run.val),trace:=node.trace++cached.trace++children.trace++run.trace}
termination_by rawK-F.depth v
decreasing_by exact child_depth_lt F child.property

theorem visitKeptNode_preserves {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (input : OrderedTreeInput F) (v : Fin rawK) (inherited : Option (Fin rawK×ℕ))
    (hinherited : inherited=parentDescriptor F keep v) (out : RewiredCache F keep) (p : Fin rawK)
    (hp : (out p).isSome=true) : ((visitKeptNode F keep input v inherited hinherited out).val.2 p).isSome=true := by
  rw [visitKeptNode]
  apply Fold.preserves (P:=fun cache : RewiredCache F keep=>(cache p).isSome=true)
  · intro child hchild cache hcache
    rw [keptChildStep_val]
    exact visitKeptNode_preserves F keep input child.val _ _ cache p hcache
  · simp only [Comp.emit_val]
    by_cases he : p=v
    · subst p;simp only [Function.update_self,Option.isSome_some]
    · rw [Function.update_of_ne he];exact hp
termination_by rawK-F.depth v
decreasing_by exact child_depth_lt F child.property

theorem visitKeptNode_present {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (input : OrderedTreeInput F) (v : Fin rawK) (inherited : Option (Fin rawK×ℕ))
    (hinherited : inherited=parentDescriptor F keep v) (out : RewiredCache F keep) (p : Fin rawK)
    (hp : F.IsAncestor v p) : ((visitKeptNode F keep input v inherited hinherited out).val.2 p).isSome=true := by
  let node:=makeRewiredNode F keep v inherited hinherited
  let children:=TerminalForestPruning.readPruningChildren F input v
  let visitor:=fun (child : {c : Fin rawK // c∈SSSP.Primitives.children F v}) incoming hincoming cache=>
    visitKeptNode F keep input child.val incoming hincoming cache
  let step:=keptChildStep F keep v node.val visitor
  have hs : ∀child∈children.val.val,∀cache : RewiredCache F keep,
      (cache p).isSome=true→((step cache child).val p).isSome=true := by
    intro child hchild cache hcache
    rw [keptChildStep_val]
    exact visitKeptNode_preserves F keep input child.val _ _ cache p hcache
  have ready : (Function.update out v (some node.val) p).isSome=true ∨
      ∃child∈children.val.val,∀cache : RewiredCache F keep,((step cache child).val p).isSome=true := by
    by_cases he : p=v
    · left;subst p;simp only [Function.update_self,Option.isSome_some]
    · obtain ⟨c,hparent,hancestor⟩:=TerminalForestPruning.descendant_child F v p hp he
      have hc : c∈children.val.val.map Subtype.val := by
        rw [children.val.property]
        exact (mem_children_iff F v c).mpr hparent
      obtain ⟨child,hchild,hvalue⟩:=List.mem_map.mp hc
      right
      refine ⟨child,hchild,fun cache=>?_⟩
      rw [keptChildStep_val]
      exact visitKeptNode_present F keep input child.val _ _ cache p (hvalue.symm ▸ hancestor)
  have hfold:=Fold.eventually step children.val.val
    (fun cache : RewiredCache F keep=>(cache p).isSome=true) hs (Function.update out v (some node.val)) ready
  rw [visitKeptNode]
  exact hfold
termination_by rawK-F.depth v
decreasing_by exact child_depth_lt F child.property
end SSSP.Primitives.KeptForest
