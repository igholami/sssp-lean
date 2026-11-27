import SSSP.Primitives.TerminalForestPruningCoverage
import SSSP.Primitives.TerminalForestPruningRootPartition
import SSSP.Primitives.TerminalForestPruningMarks
import SSSP.Primitives.ForestFoldCredit
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

theorem visitPruningNode_cost {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (v : Fin rawK) (out : PruningCache F terminal) :
    (visitPruningNode F terminal input v out).cost+11≤22*subtreeSize F v := by
  let childRun:=readPruningChildren F input v
  let visitor:=fun (child : {c : Fin rawK // c∈children F v}) (cache : PruningCache F terminal)=>
    visitPruningNode F terminal input child.val cache
  let step:=pruningChildStep F terminal v visitor
  have hs : ∀child∈childRun.val.val,∀state : ℕ×PruningCache F terminal,
      (step state child).cost+5≤22*subtreeSize F child.val := by
    intro child hchild state
    have hc:=visitPruningNode_cost F terminal input child.val state.2
    have stepBound := pruningChildStep_cost F terminal v visitor state child
    have added := Nat.add_le_add_right stepBound 5
    exact added.trans (by simpa only [Nat.add_assoc] using hc)
  have hfold:=Fold.cost_le_credit step childRun.val.val
    (fun child=>22*subtreeSize F child.val) hs (0,out)
  have hsum : (childRun.val.val.map (fun child=>22*subtreeSize F child.val)).sum=
      22*((children F v).map (subtreeSize F)).sum := by
    have he:=congrArg (fun ids : List (Fin rawK)=>
      (ids.map (fun x=>22*subtreeSize F x)).sum) childRun.val.property
    have he' : (childRun.val.val.map (fun child=>22*subtreeSize F child.val)).sum=
        ((children F v).map (fun x=>22*subtreeSize F x)).sum := by
      simpa only [List.map_map,Function.comp_def] using he
    rw [he']
    induction children F v with
    | nil=>simp
    | cons c cs ih=>simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [hsum] at hfold
  rw [visitPruningNode]
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,List.length_nil,
    List.length_replicate]
  change childRun.cost+(Comp.foldlM step (0,out) childRun.val.val).cost+
    1+1+1+1+1+3+1+11≤22*subtreeSize F v
  rw [readPruningChildren_cost,subtreeSize_eq]
  omega
termination_by rawK-F.depth v
decreasing_by exact child_depth_lt F child.property
theorem visitPruningRoot_cost {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (out : PruningCache F terminal) (root : {v : Fin rawK // F.parent v=none}) :
    (visitPruningRoot F terminal input out root).cost≤22*subtreeSize F root.val := by
  have hh:=visitPruningNode_cost F terminal input root.val out
  simp only [visitPruningRoot,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+(visitPruningNode F terminal input root.val out).cost≤22*subtreeSize F root.val
  omega

private theorem visitPruningRoot_cost_credit {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) (input : OrderedTreeInput F)
    (out : PruningCache F terminal) (root : {v : Fin rawK // F.parent v=none}) :
    (visitPruningRoot F terminal input out root).cost+5≤22*subtreeSize F root.val := by
  have hn:=visitPruningNode_cost F terminal input root.val out
  simp only [visitPruningRoot,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+(visitPruningNode F terminal input root.val out).cost+5≤_
  omega

theorem buildCompletePruningCache_cost {rawK : ℕ} (F : RootedForest rawK)
    (terminal : Fin rawK→Bool) : (buildCompletePruningCache F terminal).cost≤34*rawK+1 := by
  let input:=(buildOrderedTreeInput F).val
  let rootRun:=buildForestRoots F
  let roots:=rootRun.val
  let initial : PruningCache F terminal:=fun _=>none
  let step:=visitPruningRoot F terminal input
  have hfold:=Fold.cost_le_credit step roots (fun root=>22*subtreeSize F root.val)
    (fun root _ out=>visitPruningRoot_cost_credit F terminal input out root) initial
  have hroots : (roots.map (fun root=>subtreeSize F root.val)).sum=rawK :=
    root_subtree_sum F roots (buildForestRoots_nodup F)
      (fun v hp=>(buildForestRoots_complete F v).mpr hp)
  have hmul : (roots.map (fun root=>22*subtreeSize F root.val)).sum=
      22*(roots.map (fun root=>subtreeSize F root.val)).sum := by
    induction roots with
    | nil=>simp
    | cons r rs ih=>simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [hmul,hroots] at hfold
  have hi:=buildOrderedTreeInput_cost F
  have hr:=buildForestRoots_cost F
  change rootRun.cost≤4*rawK at hr
  unfold buildCompletePruningCache
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change (buildOrderedTreeInput F).cost+(rootRun.cost+
    (rawK+(Comp.foldlM step initial roots).cost))≤34*rawK+1
  omega

theorem buildComputedTerminalMarks_cost {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) :
    (buildComputedTerminalMarks F terminal).cost≤39*rawK+2*states+1 := by
  have hc:=buildCompletePruningCache_cost F (buildTerminalFlags terminal).val.val
  unfold buildComputedTerminalMarks
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change (buildTerminalFlags terminal).cost+
    ((buildCompletePruningCache F (buildTerminalFlags terminal).val.val).cost+
      (rawK+(copyRetainedFlags (buildCompletePruningCache F (buildTerminalFlags terminal).val.val).val
        (List.finRange rawK) (fun _=>false)).cost))≤_
  rw [copyRetainedFlags_cost,List.length_finRange,buildTerminalFlags_cost]
  omega
end SSSP.Primitives.TerminalForestPruning
