import SSSP.Primitives.KeptForestSemantics
import SSSP.Primitives.EulerTourConstruction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.KeptForest
open SSSP.Model
open scoped Classical

structure RewiredNodeInfo {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (v : Fin rawK) where
  nearest : Option (Fin rawK×ℕ)
  nearest_eq : nearest=nearestDescriptor F keep v
  parent : Option (Fin rawK)
  parent_eq : parent=rewiredParent F keep v
  depth : ℕ
  depth_eq : depth=rewiredDepth F keep v

/-- Read the retained bit and propagate the actual inherited descriptor. A
retained vertex increments the inherited compressed-depth word, or starts at
zero at a new retained root. No semantic nearest-ancestor value is computed. -/
noncomputable def makeRewiredNode {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (v : Fin rawK) (inherited : Option (Fin rawK×ℕ))
    (hinherited : inherited=parentDescriptor F keep v) : Comp (RewiredNodeInfo F keep v) :=
  let selected:=Comp.emit .arrayRead (keep v)
  let branch:=Comp.emit .branch selected.val
  let result : Comp (RewiredNodeInfo F keep v) :=
    if hkeep : branch.val=true then
      have hk : keep v=true:=hkeep
      let tag:=Comp.emit .wordCmp inherited.isSome
      let tagBranch:=Comp.emit .branch tag.val
      let counter : Comp ℕ :=
        if hsome : tagBranch.val=true then
          let entry:=inherited.get hsome
          Comp.emit .wordAdd (entry.2+1)
        else Comp.emit .wordAdd 0
      have hc : counter.val=(inherited.map (fun entry=>entry.2+1)).getD 0 := by
        cases hi : inherited with
        | none=>simp only [counter,tagBranch,tag,Comp.emit_val,hi,Option.isSome_none,
            Bool.false_eq_true,↓reduceDIte,Option.map_none,Option.getD_none]
        | some entry=>simp only [counter,tagBranch,tag,Comp.emit_val,hi,Option.isSome_some,
            ↓reduceDIte,Option.get_some,Option.map_some,Option.getD_some]
      have hdesc : some (v,counter.val)=nearestDescriptor F keep v := by
        rw [nearestDescriptor_eq]
        simp only [advanceDescriptor,hk,↓reduceIte]
        rw [←hinherited,hc]
      let info : RewiredNodeInfo F keep v := {
        nearest:=some (v,counter.val)
        nearest_eq:=hdesc
        parent:=inherited.map Prod.fst
        parent_eq:=by
          simp only [rewiredParent,hk,↓reduceIte]
          rw [←hinherited]
        depth:=counter.val
        depth_eq:=by
          simp only [rewiredDepth,hk,↓reduceIte]
          rw [←hdesc]
          rfl }
      let stored:=Comp.emitN .arrayWrite 6 info
      {val:=stored.val,trace:=tag.trace++tagBranch.trace++counter.trace++stored.trace}
    else
      have hk : keep v=false:=by
        have hn : ¬keep v=true:=hkeep
        cases hh:keep v <;> simp_all
      have hdesc : inherited=nearestDescriptor F keep v := by
        rw [nearestDescriptor_eq]
        simp only [advanceDescriptor,hk,Bool.false_eq_true,↓reduceIte]
        exact hinherited
      Comp.emitN .arrayWrite 6 {
        nearest:=inherited
        nearest_eq:=hdesc
        parent:=none
        parent_eq:=by simp only [rewiredParent,hk,Bool.false_eq_true,↓reduceIte]
        depth:=0
        depth_eq:=by simp only [rewiredDepth,hk,Bool.false_eq_true,↓reduceIte] }
  {val:=result.val,trace:=selected.trace++branch.trace++result.trace}

theorem makeRewiredNode_cost {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)
    (v : Fin rawK) (inherited : Option (Fin rawK×ℕ))
    (hinherited : inherited=parentDescriptor F keep v) :
    (makeRewiredNode F keep v inherited hinherited).cost≤11 := by
  cases inherited with
  | none=>cases hk : keep v <;> simp [makeRewiredNode,Comp.cost,Comp.emit,Comp.emitN,hk]
  | some entry=>cases hk : keep v <;> simp [makeRewiredNode,Comp.cost,Comp.emit,Comp.emitN,hk]
end SSSP.Primitives.KeptForest
