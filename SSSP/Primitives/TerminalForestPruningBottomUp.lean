import SSSP.Primitives.TerminalForestPruningRoots
import SSSP.Primitives.FoldProperties
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

private theorem foldCount_val {α C : Type} (step : (ℕ×C)→α→Comp (ℕ×C))
    (delta : α→ℕ) (items : List α)
    (hstep : ∀x∈items,∀out,(step out x).val.1=out.1+delta x) (initial : ℕ×C) :
    (Comp.foldlM step initial items).val.1=initial.1+(items.map delta).sum := by
  induction items generalizing initial with
  | nil=>simp only [Fold.nil_val,List.map_nil,List.sum_nil,Nat.add_zero]
  | cons x xs ih=>
      rw [Fold.cons_val]
      rw [ih (fun x hx=>hstep x (List.mem_cons_of_mem _ hx)),hstep x List.mem_cons_self]
      simp only [List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem boolIndicator_sum {α : Type} (flag : α→Bool) (xs : List α) :
    (xs.map (fun x=>if flag x then 1 else 0)).sum=(xs.filter flag).length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:flag x <;> simp [h,ih] <;> omega

def addLiveChild {C : Type} (count : ℕ) (live : Bool) (cache : C) : Comp (ℕ×C) :=
  Comp.bind (Comp.emit .branch live) fun selected=>
    if selected then
      Comp.bind (Comp.emit .wordAdd (count+1)) fun next=>
        Comp.emitN .arrayWrite 2 (next,cache)
    else Comp.emitN .arrayWrite 2 (count,cache)

theorem addLiveChild_val {C : Type} (count : ℕ) (live : Bool) (cache : C) :
    (addLiveChild count live cache).val.1=count+(if live then 1 else 0) := by
  cases live <;> simp [addLiveChild,Comp.bind_val',Comp.emit_val,Comp.emitN_val]

theorem addLiveChild_cache {C : Type} (count : ℕ) (live : Bool) (cache : C) :
    (addLiveChild count live cache).val.2=cache := by
  cases live <;> rfl

theorem addLiveChild_cost {C : Type} (count : ℕ) (live : Bool) (cache : C) :
    (addLiveChild count live cache).cost≤4 := by
  cases live <;> simp [addLiveChild,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,Comp.emit_val]

structure PruningNodeInfo {rawK : ℕ} (F : RootedForest rawK) (terminal : Fin rawK→Bool)
    (v : Fin rawK) where
  live : Bool
  live_eq : live=liveFlag F terminal v
  childCount : ℕ
  childCount_eq : childCount=liveChildCount F terminal v
  retained : Bool
  retained_eq : retained=keepFlag F terminal v

abbrev PruningCache {rawK : ℕ} (F : RootedForest rawK) (terminal : Fin rawK→Bool) :=
  (v : Fin rawK)→Option (PruningNodeInfo F terminal v)

noncomputable def readPruningChildren {rawK : ℕ} (F : RootedForest rawK)
    (input : OrderedTreeInput F) (v : Fin rawK) :
    Comp {ids : List {c : Fin rawK // c∈children F v} // ids.map Subtype.val=children F v} := by
  let loaded:=Comp.emit .arrayRead (input.childArray v)
  let ids : List {c : Fin rawK // c∈children F v} := loaded.val.attach.map
    (fun child=>⟨child.val,(congrArg (fun cs=>child.val∈cs) (input.childArray_eq v)).mp child.property⟩)
  have hid : ids.map Subtype.val=children F v := by
    simp only [ids,List.map_map,Function.comp_def]
    change (input.childArray v).attach.map Subtype.val=children F v
    rw [List.attach_map_subtype_val,input.childArray_eq]
  exact {val:=⟨ids,hid⟩,trace:=loaded.trace}

theorem readPruningChildren_cost {rawK : ℕ} (F : RootedForest rawK)
    (input : OrderedTreeInput F) (v : Fin rawK) : (readPruningChildren F input v).cost=1 := rfl

noncomputable def pruningChildStep {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (v : Fin rawK)
    (visit : (child : {c : Fin rawK // c∈children F v})→PruningCache F terminal→
      Comp (PruningNodeInfo F terminal child.val × PruningCache F terminal))
    (state : ℕ×PruningCache F terminal) (child : {c : Fin rawK // c∈children F v}) :
    Comp (ℕ×PruningCache F terminal) :=
  let loaded:=Comp.emit .arrayRead child
  let visited:=visit loaded.val state.2
  let live:=Comp.emit .arrayRead visited.val.1.live
  let next:=addLiveChild state.1 live.val visited.val.2
  {val:=next.val,trace:=loaded.trace++visited.trace++live.trace++next.trace}

theorem pruningChildStep_count {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (v : Fin rawK)
    (visit : (child : {c : Fin rawK // c∈children F v})→PruningCache F terminal→
      Comp (PruningNodeInfo F terminal child.val × PruningCache F terminal))
    (state : ℕ×PruningCache F terminal) (child : {c : Fin rawK // c∈children F v}) :
    (pruningChildStep F terminal v visit state child).val.1=
      state.1+(if liveFlag F terminal child.val then 1 else 0) := by
  dsimp only [pruningChildStep]
  rw [addLiveChild_val]
  have he:=(visit child state.2).val.1.live_eq
  simpa only [Comp.emit_val,he]

theorem pruningChildStep_cache {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (v : Fin rawK)
    (visit : (child : {c : Fin rawK // c∈children F v})→PruningCache F terminal→
      Comp (PruningNodeInfo F terminal child.val × PruningCache F terminal))
    (state : ℕ×PruningCache F terminal) (child : {c : Fin rawK // c∈children F v}) :
    (pruningChildStep F terminal v visit state child).val.2=(visit child state.2).val.2 := by
  dsimp only [pruningChildStep]
  exact addLiveChild_cache _ _ _

theorem pruningChildStep_cost {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (v : Fin rawK)
    (visit : (child : {c : Fin rawK // c∈children F v})→PruningCache F terminal→
      Comp (PruningNodeInfo F terminal child.val × PruningCache F terminal))
    (state : ℕ×PruningCache F terminal) (child : {c : Fin rawK // c∈children F v}) :
    (pruningChildStep F terminal v visit state child).cost≤(visit child state.2).cost+6 := by
  have ha:=addLiveChild_cost state.1 (visit child state.2).val.1.live (visit child state.2).val.2
  simp only [pruningChildStep,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+(visit child state.2).cost+1+
    (addLiveChild state.1 (visit child state.2).val.1.live (visit child state.2).val.2).cost≤
      (visit child state.2).cost+6
  omega

/-- Bottom-up child-live counts and terminal/branch flags. Every returned field
comes from child results, word comparisons or retained terminal flags; the
existential liveness predicate occurs only in certificates. -/
noncomputable def visitPruningNode {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (v : Fin rawK) (out : PruningCache F terminal) :
    Comp (PruningNodeInfo F terminal v × PruningCache F terminal) := by
  let childRun:=readPruningChildren F input v
  let visitor := fun (child : {c : Fin rawK // c∈children F v}) (cache : PruningCache F terminal)=>
    visitPruningNode F terminal input child.val cache
  let step:=pruningChildStep F terminal v visitor
  let descendants:=Comp.foldlM step (0,out) childRun.val.val
  have hstep : ∀child∈childRun.val.val,∀state,
      (step state child).val.1=state.1+(if liveFlag F terminal child.val then 1 else 0) := by
    intro child hchild state
    exact pruningChildStep_count F terminal v visitor state child
  have hcount : descendants.val.1=liveChildCount F terminal v := by
    have h:=foldCount_val step (fun child=>if liveFlag F terminal child.val then 1 else 0)
      childRun.val.val hstep (0,out)
    simp only [Nat.zero_add] at h
    rw [h]
    have hids:=childRun.val.property
    change _=((children F v).filter (liveFlag F terminal)).length
    rw [←boolIndicator_sum (liveFlag F terminal) (children F v)]
    have hh:=congrArg (fun ids : List (Fin rawK)=>
      (ids.map (fun x=>if liveFlag F terminal x then 1 else 0)).sum) hids
    simpa only [List.map_map,Function.comp_def] using hh
  let isTerminal:=Comp.emit .arrayRead (terminal v)
  let positive:=Comp.emit .wordCmp (decide (0<descendants.val.1))
  let branching:=Comp.emit .wordCmp (decide (2≤descendants.val.1))
  let live:=Comp.emit .wordBit (isTerminal.val || positive.val)
  let kept:=Comp.emit .wordBit (isTerminal.val || branching.val)
  let info : PruningNodeInfo F terminal v := {
    live:=live.val
    live_eq:=by change (terminal v || decide (0<descendants.val.1))=liveFlag F terminal v;rw [hcount,←liveFlag_eq]
    childCount:=descendants.val.1
    childCount_eq:=hcount
    retained:=kept.val
    retained_eq:=by change (terminal v || decide (2≤descendants.val.1))=keepFlag F terminal v;rw [hcount];rfl }
  let stored:=Comp.emitN .arrayWrite 3 info
  let cache:=Comp.emit .arrayWrite (Function.update descendants.val.2 v (some stored.val))
  exact {val:=(stored.val,cache.val),trace:=childRun.trace++descendants.trace++isTerminal.trace++
    positive.trace++branching.trace++live.trace++kept.trace++stored.trace++cache.trace}
termination_by rawK-F.depth v
decreasing_by
  all_goals
    try simp only [Comp.emit_val]
    exact child_depth_lt F child.property
end SSSP.Primitives.TerminalForestPruning
