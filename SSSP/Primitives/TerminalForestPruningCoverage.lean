import SSSP.Primitives.TerminalForestPruningBottomUp
import SSSP.Primitives.FoldProperties
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

theorem visitPruningNode_self {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (v : Fin rawK) (out : PruningCache F terminal) :
    (((visitPruningNode F terminal input v out).val.2 v).isSome)=true := by
  rw [visitPruningNode]
  simp only [Comp.emit_val,Comp.emitN_val,Function.update_self,Option.isSome_some]

theorem visitPruningNode_preserves {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (v : Fin rawK) (out : PruningCache F terminal) (p : Fin rawK)
    (hp : (out p).isSome=true) :
    (((visitPruningNode F terminal input v out).val.2 p).isSome)=true := by
  let childRun:=readPruningChildren F input v
  let visitor:=fun (child : {c : Fin rawK // c∈children F v}) (cache : PruningCache F terminal)=>
    visitPruningNode F terminal input child.val cache
  let step:=pruningChildStep F terminal v visitor
  have hs : ∀child∈childRun.val.val,∀state : ℕ×PruningCache F terminal,
      (state.2 p).isSome=true→((step state child).val.2 p).isSome=true := by
    intro child hchild state hstate
    rw [pruningChildStep_cache]
    exact visitPruningNode_preserves F terminal input child.val state.2 p hstate
  have hfold:=Fold.preserves step childRun.val.val
    (fun state : ℕ×PruningCache F terminal=>(state.2 p).isSome=true) hs (0,out) hp
  rw [visitPruningNode]
  simp only [Comp.emit_val,Comp.emitN_val]
  by_cases he : p=v
  · subst p
    simp only [Function.update_self,Option.isSome_some]
  · rw [Function.update_of_ne he]
    exact hfold
termination_by rawK-F.depth v
decreasing_by exact child_depth_lt F child.property

theorem visitPruningNode_present {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (v : Fin rawK) (out : PruningCache F terminal) (p : Fin rawK)
    (hp : F.IsAncestor v p) :
    (((visitPruningNode F terminal input v out).val.2 p).isSome)=true := by
  by_cases he : p=v
  · subst p;exact visitPruningNode_self F terminal input v out
  · let childRun:=readPruningChildren F input v
    let visitor:=fun (child : {c : Fin rawK // c∈children F v}) (cache : PruningCache F terminal)=>
      visitPruningNode F terminal input child.val cache
    let step:=pruningChildStep F terminal v visitor
    have hs : ∀child∈childRun.val.val,∀state : ℕ×PruningCache F terminal,
        (state.2 p).isSome=true→((step state child).val.2 p).isSome=true := by
      intro child hchild state hstate
      rw [pruningChildStep_cache]
      exact visitPruningNode_preserves F terminal input child.val state.2 p hstate
    obtain ⟨c,hparent,hancestor⟩:=descendant_child F v p hp he
    have hc : c∈childRun.val.val.map Subtype.val := by
      rw [childRun.val.property]
      exact (mem_children_iff F v c).mpr hparent
    obtain ⟨child,hchild,hvalue⟩:=List.mem_map.mp hc
    have hfold:=Fold.eventually step childRun.val.val
      (fun state : ℕ×PruningCache F terminal=>(state.2 p).isSome=true) hs (0,out)
      (Or.inr ⟨child,hchild,fun state=>by
        rw [pruningChildStep_cache]
        exact visitPruningNode_present F terminal input child.val state.2 p (hvalue.symm ▸ hancestor)⟩)
    rw [visitPruningNode]
    simp only [Comp.emit_val,Comp.emitN_val]
    rw [Function.update_of_ne he]
    exact hfold
termination_by rawK-F.depth v
decreasing_by exact child_depth_lt F child.property

noncomputable def visitPruningRoot {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (out : PruningCache F terminal) (root : {v : Fin rawK // F.parent v=none}) :
    Comp (PruningCache F terminal) :=
  let loaded:=Comp.emit .arrayRead root
  let run:=visitPruningNode F terminal input loaded.val.val out
  {val:=run.val.2,trace:=loaded.trace++run.trace}

structure CompletePruningCache {rawK : ℕ} (F : RootedForest rawK) (terminal : Fin rawK→Bool) where
  entries : PruningCache F terminal
  present : ∀v,(entries v).isSome=true

noncomputable def buildCompletePruningCache {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) : Comp (CompletePruningCache F terminal) :=
  Comp.bind (buildOrderedTreeInput F) fun input=>
    let rootRun:=buildForestRoots F
    Comp.bind (⟨⟨rootRun.val,fun v hp=>(buildForestRoots_complete F v).mpr hp⟩,rootRun.trace⟩ :
      Comp {roots : List {v : Fin rawK // F.parent v=none} //
        ∀v,F.parent v=none→v∈roots.map Subtype.val}) fun roots=>
    Comp.bind (Comp.emitN .arrayWrite rawK
      (fun v : Fin rawK=>(none : Option (PruningNodeInfo F terminal v)))) fun initial=>
      let step:=visitPruningRoot F terminal input
      let run:=Comp.foldlM step initial roots.val
      have present : ∀v,(run.val v).isSome=true := by
        intro v
        have hs : ∀root∈roots.val,∀cache : PruningCache F terminal,
            (cache v).isSome=true→((step cache root).val v).isSome=true := by
          intro root hroot cache hcache
          exact visitPruningNode_preserves F terminal input root.val cache v hcache
        have hm:=roots.property (F.rootOf v) (F.parent_rootOf v)
        obtain ⟨root,hroot,he⟩:=List.mem_map.mp hm
        have ha : F.IsAncestor root.val v := by
          rw [he]
          exact F.isAncestor_ancestorAt (Nat.zero_le _)
        exact Fold.eventually step roots.val (fun cache : PruningCache F terminal=>(cache v).isSome=true)
          hs initial (Or.inr ⟨root,hroot,fun cache=>visitPruningNode_present F terminal input root.val cache v ha⟩)
      {val:=⟨run.val,present⟩,trace:=run.trace}

noncomputable def CompletePruningCache.get {rawK : ℕ} {F : RootedForest rawK}
    {terminal : Fin rawK→Bool} (cache : CompletePruningCache F terminal) (v : Fin rawK) :
    PruningNodeInfo F terminal v := (cache.entries v).get (cache.present v)
end SSSP.Primitives.TerminalForestPruning
