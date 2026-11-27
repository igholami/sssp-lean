import SSSP.Primitives.TerminalForestPruningSemantics
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

noncomputable def collectForestRoots {rawK : ℕ} (F : RootedForest rawK) :
    List (Fin rawK)→Comp (List {v : Fin rawK // F.parent v=none})
  | []=>Comp.pure []
  | v::vs=>
      let loaded:=Comp.emit .arrayRead (F.parent v)
      let test:=Comp.emit .wordCmp loaded.val.isNone
      let branch:=Comp.emit .branch test.val
      let rest:=collectForestRoots F vs
      let result : Comp (List {v : Fin rawK // F.parent v=none}) :=
        if hroot : branch.val=true then
          have hp : F.parent v=none := by
            change (F.parent v).isNone=true at hroot
            cases he : F.parent v with
            | none=>rfl
            | some p=>simp only [he,Option.isNone_some,Bool.false_eq_true] at hroot
          Comp.emit .arrayWrite (⟨v,hp⟩::rest.val)
        else Comp.pure rest.val
      {val:=result.val,trace:=loaded.trace++test.trace++branch.trace++rest.trace++result.trace}

theorem collectForestRoots_val {rawK : ℕ} (F : RootedForest rawK) (vs : List (Fin rawK)) :
    ((collectForestRoots F vs).val.map Subtype.val)=vs.filter (fun v=>decide (F.parent v=none)) := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
      cases hp : F.parent v with
      | none=>simp only [collectForestRoots,Comp.emit_val,hp,Option.isNone_none,↓reduceDIte,
          List.map_cons,ih,List.filter_cons,decide_true,↓reduceIte]
      | some p=>simp only [collectForestRoots,Comp.emit_val,hp,Option.isNone_some,Bool.false_eq_true,
          ↓reduceDIte,Comp.pure_val,ih,List.filter_cons,Option.some_ne_none,decide_false,↓reduceIte]

theorem collectForestRoots_cost {rawK : ℕ} (F : RootedForest rawK) (vs : List (Fin rawK)) :
    (collectForestRoots F vs).cost≤4*vs.length := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
      cases hp : F.parent v with
      | none=>
          simp only [collectForestRoots,Comp.cost,List.length_append,Comp.emit,List.length_singleton,
            Comp.emit_val,hp,Option.isNone_none,↓reduceDIte,List.length_cons]
          change 1+1+1+(collectForestRoots F vs).cost+1≤_
          omega
      | some p=>
          simp only [collectForestRoots,Comp.cost,List.length_append,Comp.emit,List.length_singleton,
            Comp.emit_val,hp,Option.isNone_some,Bool.false_eq_true,↓reduceDIte,Comp.pure,List.length_nil,List.length_cons]
          change 1+1+1+(collectForestRoots F vs).cost+0≤_
          omega

noncomputable def buildForestRoots {rawK : ℕ} (F : RootedForest rawK) :=
  collectForestRoots F (List.finRange rawK)

theorem buildForestRoots_complete {rawK : ℕ} (F : RootedForest rawK) (v : Fin rawK) :
    v∈((buildForestRoots F).val.map Subtype.val) ↔ F.parent v=none := by
  rw [buildForestRoots,collectForestRoots_val]
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

theorem buildForestRoots_nodup {rawK : ℕ} (F : RootedForest rawK) :
    ((buildForestRoots F).val.map Subtype.val).Nodup := by
  rw [buildForestRoots,collectForestRoots_val]
  exact (List.nodup_finRange _).filter _

theorem buildForestRoots_cost {rawK : ℕ} (F : RootedForest rawK) :
    (buildForestRoots F).cost≤4*rawK := by
  simpa only [buildForestRoots,List.length_finRange] using collectForestRoots_cost F (List.finRange rawK)
end SSSP.Primitives.TerminalForestPruning
