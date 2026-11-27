import SSSP.Primitives.TerminalForestPruningCoverage
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

noncomputable def copyRetainedFlags {rawK : ℕ} {F : RootedForest rawK}
    {terminal : Fin rawK→Bool} (cache : CompletePruningCache F terminal) :
    List (Fin rawK)→(Fin rawK→Bool)→Comp (Fin rawK→Bool)
  | [],out=>Comp.pure out
  | v::vs,out=>
      let pointer:=Comp.emit .arrayRead (cache.entries v)
      let node:=pointer.val.get (cache.present v)
      let flag:=Comp.emit .arrayRead node.retained
      let written:=Comp.emit .arrayWrite (Function.update out v flag.val)
      let rest:=copyRetainedFlags cache vs written.val
      {val:=rest.val,trace:=pointer.trace++flag.trace++written.trace++rest.trace}

theorem copyRetainedFlags_val {rawK : ℕ} {F : RootedForest rawK}
    {terminal : Fin rawK→Bool} (cache : CompletePruningCache F terminal)
    (vs : List (Fin rawK)) (out : Fin rawK→Bool) (v : Fin rawK) :
    (copyRetainedFlags cache vs out).val v=
      if v∈vs then keepFlag F terminal v else out v := by
  induction vs generalizing out with
  | nil=>simp [copyRetainedFlags]
  | cons w ws ih=>
      simp only [copyRetainedFlags,Comp.emit_val,ih]
      by_cases hv : v∈ws
      · simp only [hv,List.mem_cons,or_true,↓reduceIte]
      · by_cases he : v=w
        · subst v
          simp only [hv,List.mem_cons_self,↓reduceIte,Function.update_self]
          exact (cache.get w).retained_eq
        · simp only [hv,List.mem_cons,he,false_or,↓reduceIte,Function.update_of_ne he]

theorem copyRetainedFlags_cost {rawK : ℕ} {F : RootedForest rawK}
    {terminal : Fin rawK→Bool} (cache : CompletePruningCache F terminal)
    (vs : List (Fin rawK)) (out : Fin rawK→Bool) :
    (copyRetainedFlags cache vs out).cost=3*vs.length := by
  induction vs generalizing out with
  | nil=>rfl
  | cons v vs ih=>
      simp only [copyRetainedFlags,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
      change 1+1+1+(copyRetainedFlags cache vs (Function.update out v (cache.get v).retained)).cost=3*(vs.length+1)
      rw [ih]
      omega

structure ComputedTerminalMarks {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) where
  terminalFlags : Fin rawK→Bool
  terminalFlags_eq : ∀v,terminalFlags v=true ↔ ∃s,terminal s=v
  nodeCache : CompletePruningCache F terminalFlags
  retained : Fin rawK→Bool
  retained_eq : ∀v,retained v=keepFlag F terminalFlags v

/-- Build terminal flags, traverse actual child/root arrays bottom-up, and
copy the returned terminal/branch decision words into the retained-bit array. -/
noncomputable def buildComputedTerminalMarks {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) : Comp (ComputedTerminalMarks F terminal) :=
  Comp.bind (buildTerminalFlags terminal) fun terminalFlags=>
  Comp.bind (buildCompletePruningCache F terminalFlags.val) fun cache=>
  Comp.bind (Comp.emitN .arrayWrite rawK (fun _ : Fin rawK=>false)) fun initial=>
    let run:=copyRetainedFlags cache (List.finRange rawK) initial
    { val := {
        terminalFlags:=terminalFlags.val
        terminalFlags_eq:=terminalFlags.property
        nodeCache:=cache
        retained:=run.val
        retained_eq:=fun v=>by
          rw [copyRetainedFlags_val]
          simp only [List.mem_finRange,↓reduceIte] }
      trace:=run.trace }
end SSSP.Primitives.TerminalForestPruning
