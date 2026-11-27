import SSSP.Primitives.KeptForestTraversal
import SSSP.Primitives.KeptForestLCA
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.KeptForest
open SSSP.Model
open scoped Classical

noncomputable def visitKeptRoot {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (input : OrderedTreeInput F) (out : RewiredCache F keep)
    (root : {v : Fin rawK // F.parent v=none}) : Comp (RewiredCache F keep) :=
  let loaded:=Comp.emit .arrayRead root
  have hroot : (none : Option (Fin rawK×ℕ))=parentDescriptor F keep loaded.val.val := by
    unfold parentDescriptor
    rw [loaded.val.property]
    rfl
  let run:=visitKeptNode F keep input loaded.val.val none hroot out
  {val:=run.val.2,trace:=loaded.trace++run.trace}

structure CompleteRewiredCache {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool) where
  entries : RewiredCache F keep
  present : ∀v,(entries v).isSome=true

noncomputable def buildCompleteRewiredCache {rawK : ℕ} (F : RootedForest rawK)
    (keep : Fin rawK→Bool) : Comp (CompleteRewiredCache F keep) :=
  Comp.bind (buildOrderedTreeInput F) fun input=>
    let rootRun:=TerminalForestPruning.buildForestRoots F
    Comp.bind (⟨⟨rootRun.val,fun v hp=>(TerminalForestPruning.buildForestRoots_complete F v).mpr hp⟩,rootRun.trace⟩ :
      Comp {roots : List {v : Fin rawK // F.parent v=none} //
        ∀v,F.parent v=none→v∈roots.map Subtype.val}) fun roots=>
    Comp.bind (Comp.emitN .arrayWrite rawK
      (fun v : Fin rawK=>(none : Option (RewiredNodeInfo F keep v)))) fun initial=>
      let step:=visitKeptRoot F keep input
      let run:=Comp.foldlM step initial roots.val
      have present : ∀v,(run.val v).isSome=true := by
        intro v
        have hs : ∀root∈roots.val,∀cache : RewiredCache F keep,
            (cache v).isSome=true→((step cache root).val v).isSome=true := by
          intro root hroot cache hcache
          exact visitKeptNode_preserves F keep input root.val _ _ cache v hcache
        have hm:=roots.property (F.rootOf v) (F.parent_rootOf v)
        obtain ⟨root,hroot,he⟩:=List.mem_map.mp hm
        have ha : F.IsAncestor root.val v :=by rw [he];exact F.isAncestor_rootOf v
        exact Fold.eventually step roots.val (fun cache : RewiredCache F keep=>(cache v).isSome=true)
          hs initial (Or.inr ⟨root,hroot,fun cache=>visitKeptNode_present F keep input root.val _ _ cache v ha⟩)
      {val:=⟨run.val,present⟩,trace:=run.trace}

noncomputable def CompleteRewiredCache.get {rawK : ℕ} {F : RootedForest rawK}
    {keep : Fin rawK→Bool} (cache : CompleteRewiredCache F keep) (v : Fin rawK) :
    RewiredNodeInfo F keep v := (cache.entries v).get (cache.present v)

abbrev RewiredArrays (rawK : ℕ) := (Fin rawK→Option (Fin rawK)) × (Fin rawK→ℕ)

noncomputable def copyRewiredArrays {rawK : ℕ} {F : RootedForest rawK}
    {keep : Fin rawK→Bool} (cache : CompleteRewiredCache F keep) :
    List (Fin rawK)→RewiredArrays rawK→Comp (RewiredArrays rawK)
  | [],out=>Comp.pure out
  | v::vs,out=>
      let pointer:=Comp.emit .arrayRead (cache.entries v)
      let info:=pointer.val.get (cache.present v)
      let loaded:=Comp.emitN .arrayRead 3 (info.parent,info.depth)
      let written:=Comp.emitN .arrayWrite 3
        (Function.update out.1 v loaded.val.1,Function.update out.2 v loaded.val.2)
      let rest:=copyRewiredArrays cache vs written.val
      {val:=rest.val,trace:=pointer.trace++loaded.trace++written.trace++rest.trace}

theorem copyRewiredArrays_val {rawK : ℕ} {F : RootedForest rawK}
    {keep : Fin rawK→Bool} (cache : CompleteRewiredCache F keep)
    (vs : List (Fin rawK)) (out : RewiredArrays rawK) (v : Fin rawK) :
    ((copyRewiredArrays cache vs out).val.1 v,(copyRewiredArrays cache vs out).val.2 v)=
      if v∈vs then (rewiredParent F keep v,rewiredDepth F keep v) else (out.1 v,out.2 v) := by
  induction vs generalizing out with
  | nil=>simp [copyRewiredArrays]
  | cons w ws ih=>
      simp only [copyRewiredArrays,Comp.emit_val,Comp.emitN_val,ih]
      by_cases hv : v∈ws
      · simp only [hv,List.mem_cons,or_true,↓reduceIte]
      · by_cases he : v=w
        · subst v
          simp only [hv,List.mem_cons_self,↓reduceIte,Function.update_self]
          exact Prod.ext (cache.get w).parent_eq (cache.get w).depth_eq
        · simp only [hv,List.mem_cons,he,false_or,↓reduceIte,Function.update_of_ne he]

theorem copyRewiredArrays_cost {rawK : ℕ} {F : RootedForest rawK}
    {keep : Fin rawK→Bool} (cache : CompleteRewiredCache F keep)
    (vs : List (Fin rawK)) (out : RewiredArrays rawK) :
    (copyRewiredArrays cache vs out).cost=7*vs.length := by
  induction vs generalizing out with
  | nil=>rfl
  | cons v vs ih=>
      simp only [copyRewiredArrays,Comp.cost,List.length_append,Comp.emit,Comp.emitN,
        List.length_cons,List.length_nil,List.length_replicate]
      change 1+3+3+(copyRewiredArrays cache vs
        (Function.update out.1 v (cache.get v).parent,Function.update out.2 v (cache.get v).depth)).cost=7*(vs.length+1)
      rw [ih]
      omega

structure ComputedKeptForest {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool) where
  cache : CompleteRewiredCache F keep
  forest : RootedForest rawK
  parent_eq : ∀v,forest.parent v=rewiredParent F keep v
  depth_eq : ∀v,forest.depth v=rewiredDepth F keep v

/-- Copy the actually returned parent/depth fields into the output forest.
Discarded IDs remain isolated roots; no terminal-free component is introduced. -/
noncomputable def buildComputedKeptForest {rawK : ℕ} (F : RootedForest rawK)
    (keep : Fin rawK→Bool) : Comp (ComputedKeptForest F keep) :=
  Comp.bind (buildCompleteRewiredCache F keep) fun cache=>
  Comp.bind (Comp.emitN .arrayWrite (3*rawK)
    ((fun _ : Fin rawK=>none),(fun _ : Fin rawK=>0))) fun initial=>
    let copies:=copyRewiredArrays cache (List.finRange rawK) initial
    have he : ∀v,(copies.val.1 v,copies.val.2 v)=(rewiredParent F keep v,rewiredDepth F keep v) := by
      intro v
      rw [copyRewiredArrays_val]
      simp only [List.mem_finRange,↓reduceIte]
    have hp : ∀v,copies.val.1 v=rewiredParent F keep v:=fun v=>congrArg Prod.fst (he v)
    have hd : ∀v,copies.val.2 v=rewiredDepth F keep v:=fun v=>congrArg Prod.snd (he v)
    let forest : RootedForest rawK := {
      parent:=copies.val.1
      depth:=copies.val.2
      depth_root:=fun v hroot=>(hd v).trans (rewired_depth_root F keep v ((hp v).symm.trans hroot))
      depth_parent:=fun v p hparent=>(hd v).trans
        ((rewired_depth_parent F keep v p ((hp v).symm.trans hparent)).trans
          (congrArg (fun d=>d+1) (hd p).symm)) }
    {val:=⟨cache,forest,hp,hd⟩,trace:=copies.trace}

namespace ComputedKeptForest
variable {rawK : ℕ} {F : RootedForest rawK} {keep : Fin rawK→Bool} (data : ComputedKeptForest F keep)

noncomputable def nearest (v : Fin rawK) : Option (Fin rawK) := (data.cache.get v).nearest.map Prod.fst

theorem nearest_eq (v : Fin rawK) : data.nearest v=nearestKept F keep v :=
  congrArg (Option.map Prod.fst) (data.cache.get v).nearest_eq

private theorem forest_ext {n : ℕ} (left right : RootedForest n)
    (hp : left.parent=right.parent) (hd : left.depth=right.depth) : left=right := by
  cases left
  cases right
  cases hp
  cases hd
  rfl

theorem forest_eq_semantic : data.forest=semanticForest F keep := by
  have hp : data.forest.parent=(semanticForest F keep).parent:=funext data.parent_eq
  have hd : data.forest.depth=(semanticForest F keep).depth:=funext data.depth_eq
  exact forest_ext data.forest (semanticForest F keep) hp hd

theorem ancestor (a v : Fin rawK) (hv : keep v=true) :
    data.forest.IsAncestor a v ↔ F.IsAncestor a v ∧ keep a=true := by
  rw [data.forest_eq_semantic]
  exact semanticForest_ancestor F keep a v hv

theorem nearest_recurrence (v : Fin rawK) :
    data.nearest v=(if keep v then some v else (F.parent v).bind data.nearest) := by
  have he : data.nearest=nearestKept F keep:=funext data.nearest_eq
  rw [he]
  exact nearestKept_eq F keep v

theorem parent_nearest (v : Fin rawK) :
    data.forest.parent v=(if keep v then (F.parent v).bind data.nearest else none) := by
  rw [data.parent_eq]
  have he : data.nearest=nearestKept F keep:=funext data.nearest_eq
  rw [he]
  unfold rewiredParent parentDescriptor nearestKept
  cases keep v <;> cases F.parent v <;> rfl
theorem nearest_some (v a : Fin rawK) (h : data.nearest v=some a) :
    keep a=true ∧ F.IsAncestor a v ∧ ∀b,keep b=true→F.IsAncestor b v→F.IsAncestor b a :=
  nearestKept_some F keep v a ((data.nearest_eq v).symm.trans h)

theorem nearest_none (v : Fin rawK) (h : data.nearest v=none) :
    ∀a,keep a=true→¬F.IsAncestor a v := nearestKept_none F keep v ((data.nearest_eq v).symm.trans h)

theorem lca_nearest (u v : Fin rawK) (hu : keep u=true) (hv : keep v=true) :
    data.forest.lca u v=(F.lca u v).bind data.nearest :=
  F.lca_nearestKept data.forest keep data.nearest data.ancestor data.nearest_some data.nearest_none u v hu hv
end ComputedKeptForest
end SSSP.Primitives.KeptForest
