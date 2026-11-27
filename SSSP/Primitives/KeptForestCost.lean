import SSSP.Primitives.KeptForestConstruction
import SSSP.Primitives.ForestFoldCredit
import SSSP.Primitives.TerminalForestPruningRootPartition
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.KeptForest
open SSSP.Model
open scoped Classical

theorem visitKeptNode_cost {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (input : OrderedTreeInput F) (v : Fin rawK) (inherited : Option (Fin rawK×ℕ))
    (hinherited : inherited=parentDescriptor F keep v) (out : RewiredCache F keep) :
    (visitKeptNode F keep input v inherited hinherited out).cost+9≤23*subtreeSize F v := by
  let node:=makeRewiredNode F keep v inherited hinherited
  let children:=TerminalForestPruning.readPruningChildren F input v
  let visitor:=fun (child : {c : Fin rawK // c∈SSSP.Primitives.children F v}) incoming hincoming cache=>
    visitKeptNode F keep input child.val incoming hincoming cache
  let step:=keptChildStep F keep v node.val visitor
  have hs : ∀child∈children.val.val,∀cache : RewiredCache F keep,
      (step cache child).cost+5≤23*subtreeSize F child.val := by
    intro child hchild cache
    have hc:=visitKeptNode_cost F keep input child.val node.val.nearest
      (childInherited_eq F keep v node.val child) cache
    rw [keptChildStep_cost]
    simpa only [Nat.add_assoc] using hc
  have hfold:=Fold.cost_le_credit step children.val.val (fun child=>23*subtreeSize F child.val) hs
    (Function.update out v (some node.val))
  have hsum : (children.val.val.map (fun child=>23*subtreeSize F child.val)).sum=
      23*((SSSP.Primitives.children F v).map (subtreeSize F)).sum := by
    have he:=congrArg (fun ids : List (Fin rawK)=>
      (ids.map (fun x=>23*subtreeSize F x)).sum) children.val.property
    have he' : (children.val.val.map (fun child=>23*subtreeSize F child.val)).sum=
        ((SSSP.Primitives.children F v).map (fun x=>23*subtreeSize F x)).sum := by
      simpa only [List.map_map,Function.comp_def] using he
    rw [he']
    induction SSSP.Primitives.children F v with
    | nil=>simp
    | cons c cs ih=>simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [hsum] at hfold
  have hn:=makeRewiredNode_cost F keep v inherited hinherited
  change node.cost≤11 at hn
  rw [visitKeptNode]
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change node.cost+1+children.cost+
    (Comp.foldlM step (Function.update out v (some node.val)) children.val.val).cost+9≤23*subtreeSize F v
  rw [TerminalForestPruning.readPruningChildren_cost,subtreeSize_eq]
  omega
termination_by rawK-F.depth v
decreasing_by exact child_depth_lt F child.property

theorem visitKeptRoot_cost {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (input : OrderedTreeInput F) (out : RewiredCache F keep)
    (root : {v : Fin rawK // F.parent v=none}) :
    (visitKeptRoot F keep input out root).cost≤23*subtreeSize F root.val := by
  have hr : (none : Option (Fin rawK×ℕ))=parentDescriptor F keep root.val:=by
    unfold parentDescriptor;rw [root.property];rfl
  have hh:=visitKeptNode_cost F keep input root.val none hr out
  simp only [visitKeptRoot,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+(visitKeptNode F keep input root.val none hr out).cost≤23*subtreeSize F root.val
  omega

private theorem visitKeptRoot_cost_credit {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (input : OrderedTreeInput F) (out : RewiredCache F keep)
    (root : {v : Fin rawK // F.parent v=none}) :
    (visitKeptRoot F keep input out root).cost+5≤23*subtreeSize F root.val := by
  have hr : (none : Option (Fin rawK×ℕ))=parentDescriptor F keep root.val:=by
    unfold parentDescriptor;rw [root.property];rfl
  have hn:=visitKeptNode_cost F keep input root.val none hr out
  simp only [visitKeptRoot,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+(visitKeptNode F keep input root.val none hr out).cost+5≤_
  omega

theorem buildCompleteRewiredCache_cost {rawK : ℕ} (F : RootedForest rawK)
    (keep : Fin rawK→Bool) : (buildCompleteRewiredCache F keep).cost≤35*rawK+1 := by
  let input:=(buildOrderedTreeInput F).val
  let rootRun:=TerminalForestPruning.buildForestRoots F
  let roots:=rootRun.val
  let initial : RewiredCache F keep:=fun _=>none
  let step:=visitKeptRoot F keep input
  have hfold:=Fold.cost_le_credit step roots (fun root=>23*subtreeSize F root.val)
    (fun root _ out=>visitKeptRoot_cost_credit F keep input out root) initial
  have hroots : (roots.map (fun root=>subtreeSize F root.val)).sum=rawK :=
    TerminalForestPruning.root_subtree_sum F roots (TerminalForestPruning.buildForestRoots_nodup F)
      (fun v hp=>(TerminalForestPruning.buildForestRoots_complete F v).mpr hp)
  have hmul : (roots.map (fun root=>23*subtreeSize F root.val)).sum=
      23*(roots.map (fun root=>subtreeSize F root.val)).sum := by
    induction roots with
    | nil=>simp
    | cons r rs ih=>simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [hmul,hroots] at hfold
  have hi:=buildOrderedTreeInput_cost F
  have hr:=TerminalForestPruning.buildForestRoots_cost F
  change rootRun.cost≤4*rawK at hr
  unfold buildCompleteRewiredCache
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change (buildOrderedTreeInput F).cost+(rootRun.cost+
    (rawK+(Comp.foldlM step initial roots).cost))≤35*rawK+1
  omega

theorem buildComputedKeptForest_cost {rawK : ℕ} (F : RootedForest rawK)
    (keep : Fin rawK→Bool) : (buildComputedKeptForest F keep).cost≤45*rawK+1 := by
  have hc:=buildCompleteRewiredCache_cost F keep
  unfold buildComputedKeptForest
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change (buildCompleteRewiredCache F keep).cost+
    (3*rawK+(copyRewiredArrays (buildCompleteRewiredCache F keep).val
      (List.finRange rawK) ((fun _=>none),(fun _=>0))).cost)≤_
  rw [copyRewiredArrays_cost,List.length_finRange]
  omega
end SSSP.Primitives.KeptForest
