import SSSP.Primitives.RegisterPackedDyadicSplit

/-! Successful splits retain the completed physical routing trees. Both
rebuilds and the final flag store mutate separate scalar columns. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 2400000
-- Omit optional editor premise indexing for dependent split-state proofs;
-- elaboration and mandatory kernel checking remain unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "performRegisteredSplit_layout"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "splitRegisteredWithin_layout"
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState
attribute [local irreducible] rebuildComponent performRegisteredSplit finishRegisteredSplit splitRegisteredFromLeft

theorem finishRegisteredSplit_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots)
    (high : Fin (slots+1)) (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ) (updated : RegisterDyadicState capacity slots k live)
    (run : (state.finishRegisteredSplit position high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    updated.layout=state.layout := by
  unfold finishRegisteredSplit at run
  obtain ⟨rebuilt,rebuildRun,markRun⟩:=bindRegisteredOption_some _ _ updated run
  have actualRun : (state.rebuildComponent position high root fuel tree fuel_eq clipLower clipUpper).val=some rebuilt := by
    simpa only [Comp.invoke_val] using rebuildRun
  have layout:=state.rebuildComponent_routing position high root fuel tree fuel_eq clipLower clipUpper rebuilt actualRun
  have same : (rebuilt.markCut position).val=updated := by
    apply Option.some.inj
    simpa only [Comp.bind_val',Comp.invoke_val,Comp.pure_val] using markRun
  exact (congrArg RegisterDyadicState.layout same).symm.trans
    ((rebuilt.markCut_layout position).trans layout)

theorem splitRegisteredFromLeft_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state left : RegisterDyadicState capacity slots k live) (position owner : Fin slots)
    (high : Fin (slots+1)) (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ)
    (leftRun : (state.rebuildComponent owner ⟨position.val,by omega⟩ root fuel tree fuel_eq clipLower clipUpper).val=some left)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.splitRegisteredFromLeft left position owner high root fuel tree fuel_eq clipLower clipUpper leftRun).val=some updated) :
    updated.layout=state.layout := by
  unfold splitRegisteredFromLeft at run
  have layout:=state.rebuildComponent_routing owner ⟨position.val,by omega⟩ root fuel tree fuel_eq clipLower clipUpper left leftRun
  let leftRoot:=RegisterDyadicLayout.castNode layout root
  have leftTree:=RegisterDyadicLayout.castNode_tree layout root base height tree
  have nextRun : (left.finishRegisteredSplit position high leftRoot fuel leftTree fuel_eq clipLower clipUpper).val=some updated := run
  exact (left.finishRegisteredSplit_layout position high leftRoot fuel leftTree fuel_eq clipLower clipUpper updated nextRun).trans layout

theorem performRegisteredSplit_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position owner : Fin slots)
    (high : Fin (slots+1)) (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ) (updated : RegisterDyadicState capacity slots k live)
    (run : (state.performRegisteredSplit position owner high root fuel tree fuel_eq clipLower clipUpper).val=some updated) :
    updated.layout=state.layout := by
  unfold performRegisteredSplit at run
  obtain ⟨left,leftRun,nextRun⟩:=bindRegisteredOption_some _ _ updated run
  have actualRun : (state.rebuildComponent owner ⟨position.val,by omega⟩ root fuel tree fuel_eq clipLower clipUpper).val=some left := by
    simpa only [Comp.invoke_val] using leftRun
  exact state.splitRegisteredFromLeft_layout left position owner high root fuel tree fuel_eq
    clipLower clipUpper actualRun updated nextRun

set_option backward.isDefEq.respectTransparency true in
theorem splitRegisteredWithin_layout {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (position : Fin slots)
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (lowerWord upperWord : ℕ) (updated : RegisterDyadicState capacity slots k live)
    (run : (state.splitRegisteredWithin position root fuel tree fuel_eq lowerWord upperWord).val=some updated) :
    updated.layout=state.layout := by
  unfold splitRegisteredWithin at run
  simp only [Comp.bind_val',Comp.invoke_val,Comp.branchValue_val] at run
  by_cases before : position.val ≤ lowerWord
  · simp only [Comp.wordLe_val,decide_eq_true before,ite_true,Comp.pure_val] at run
    exact (congrArg RegisterDyadicState.layout (Option.some.inj run)).symm
  · simp only [Comp.wordLe_val,decide_eq_false before,Bool.false_eq_true,ite_false,
      Comp.bind_val',Comp.invoke_val,Comp.branchValue_val] at run
    by_cases after : upperWord ≤ position.val
    · simp only [decide_eq_true after,ite_true,Comp.pure_val] at run
      exact (congrArg RegisterDyadicState.layout (Option.some.inj run)).symm
    · simp only [decide_eq_false after,Bool.false_eq_true,ite_false,
        Comp.bind_val',Comp.invoke_val,Comp.branchValue_val] at run
      cases cut : (readRetainedScalar state.cutFlag state.cutFlag_owned position).val with
      | true=>
        simp only [cut,ite_true,Comp.pure_val] at run
        exact (congrArg RegisterDyadicState.layout (Option.some.inj run)).symm
      | false=>
        -- The frame is independent of the values read from these columns.
        -- Keep those actual returned registers abstract instead of expanding
        -- their full scalar-array denotations inside the dispatch proof.
        simp only [cut,Bool.false_eq_true,ite_false,Comp.bind_val',Comp.invoke_val,
          Comp.branchValue_val] at run
        let node:=(state.nodeOf.read position).val
        let owner:=(state.nodeOwner.read node).val
        let high:=(state.descriptorHigh.read owner).val
        let lower:=(state.layout.lower.read node).val
        let upper:=(state.layout.upper.read node).val
        by_cases straddles : lower.val < position.val
        · dsimp only [lower,node] at straddles
          simp only [Comp.wordLt_val,decide_eq_true straddles,ite_true] at run
          exact state.performRegisteredSplit_layout position owner high root fuel tree fuel_eq
            lower.val upper.val updated run
        · dsimp only [lower,node] at straddles
          simp only [Comp.wordLt_val,decide_eq_false straddles,Bool.false_eq_true,ite_false] at run
          exact state.performRegisteredSplit_layout position owner high root fuel tree fuel_eq
            lower.val lower.val updated run

end RegisterDyadicState
end SSSP.Primitives
