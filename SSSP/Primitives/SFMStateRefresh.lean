import SSSP.Primitives.RegisterRangeMinimumCorrectness
import SSSP.Primitives.SFMHandleRangeFill

/-! Refresh only a newly exposed dyadic node. Its keys are scanned, its minimum
is stored in four scalar columns, and precisely its member positions receive
the node handle. This is the scan work charged by the paper's split potential.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] def withNodeColumns {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (minimum : RegisterKeyColumns capacity state.layout.nodes k live)
    (members : SFMHandleColumn capacity slots state.layout.nodes live)
    (finiteSpan : minimum.finite.span=state.nodeMinimum.finite.span)
    (positiveSpan : minimum.positive.span=state.nodeMinimum.positive.span)
    (negativeSpan : minimum.negative.span=state.nodeMinimum.negative.span)
    (indexSpan : minimum.index.span=state.nodeMinimum.index.span)
    (membersSpan : members.table.span=state.nodeOf.table.span) :
    RegisterDyadicState capacity slots k live := {
  state with nodeMinimum := minimum
             nodeOf := members
             memory_disjoint := by
               simpa only [finiteSpan,positiveSpan,negativeSpan,indexSpan,membersSpan] using state.memory_disjoint }

noncomputable def refreshNode {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    Comp (RegisterDyadicState capacity slots k live) :=
  (Comp.invoke fun _=>state.layout.lower.read node).bindCertified fun lower hlower =>
  (Comp.invoke fun _=>state.layout.upper.read node).bindCertified fun upper hupper =>
    have hl : lower=(state.layout.lower.view node) := hlower.trans (SFMHandleColumn.read_val _ _)
    have hu : upper=(state.layout.upper.view node) := hupper.trans (SFMHandleColumn.read_val _ _)
    have inside : lower.val<upper.val := by rw [hl,hu];exact proper
    have limit : upper.val≤slots := by rw [hu];exact bounded
    let start : Fin slots := ⟨lower.val,by omega⟩
    (Comp.wordSub upper.val lower.val).bindCertified fun width hwidth =>
    (Comp.invoke fun _=>scanRegisterRange state.keys start upper.val inside limit).bindCertified fun best hbest =>
    (Comp.invoke fun _=>state.nodeMinimum.write node best).bindCertified fun minimum hminimum =>
    (Comp.invoke fun _=>fillSFMHandleRange state.nodeOf lower.val width node
      (by rw [hwidth,Comp.wordSub_val];omega)).bindCertified fun members hmembers =>
      have hf : minimum.finite.span=state.nodeMinimum.finite.span := by
        rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_finite_span]
      have hp : minimum.positive.span=state.nodeMinimum.positive.span := by
        rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_positive_span]
      have hn : minimum.negative.span=state.nodeMinimum.negative.span := by
        rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_negative_span]
      have hi : minimum.index.span=state.nodeMinimum.index.span := by
        rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_index_span]
      have hm : members.table.span=state.nodeOf.table.span := by
        rw [hmembers,Comp.invoke_val,fillSFMHandleRange_span]
      Comp.pure (state.withNodeColumns minimum members hf hp hn hi hm)

theorem refreshNode_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    (state.refreshNode node proper bounded).cost≤
      62*((state.layout.upper.view node).val-(state.layout.lower.view node).val)+38 := by
  let lower : Fin slots := ⟨(state.layout.lower.view node).val,by omega⟩
  have scan := scanRegisterRange_cost state.keys lower (state.layout.upper.view node).val proper bounded
  change (scanRegisterRange state.keys lower (state.layout.upper.view node).val proper bounded).cost ≤
    52*((state.layout.upper.view node).val-(state.layout.lower.view node).val) at scan
  have store := RegisterKeyColumns.write_cost state.nodeMinimum node
    (scanRegisterRange state.keys lower (state.layout.upper.view node).val proper bounded).val
  simp only [refreshNode,Comp.bindCertified_cost,Comp.bindCertified_val,Comp.invoke_cost,Comp.invoke_val,
    SFMHandleColumn.read_cost,SFMHandleColumn.read_val,Comp.wordSub_cost,Comp.wordSub_val,
    fillSFMHandleRange_cost,Comp.pure_cost]
  change 5+(5+(1+((1+(scanRegisterRange state.keys lower (state.layout.upper.view node).val proper bounded).cost)+
    ((1+(state.nodeMinimum.write node (scanRegisterRange state.keys lower (state.layout.upper.view node).val proper bounded).val).cost)+
      (1+(10*((state.layout.upper.view node).val-(state.layout.lower.view node).val)+2))))))≤_
  omega

/-- Refreshing cache storage does not rewrite the input key cells. -/
theorem refreshNode_keys {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    (state.refreshNode node proper bounded).val.keys=state.keys := rfl

theorem refreshNode_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) :
    ((state.refreshNode node proper bounded).val.nodeMinimum.entry node) =
      (scanRegisterRange state.keys ⟨(state.layout.lower.view node).val,by omega⟩
        (state.layout.upper.view node).val proper bounded).val := by
  simp only [refreshNode,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
    Comp.pure_val,withNodeColumns,RegisterKeyColumns.write_same]

theorem refreshNode_members {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (node : Fin state.layout.nodes)
    (proper : (state.layout.lower.view node).val<(state.layout.upper.view node).val)
    (bounded : (state.layout.upper.view node).val≤slots) (i : Fin slots) :
    (state.refreshNode node proper bounded).val.nodeOf.view i =
      if (state.layout.lower.view node).val ≤ i.val ∧ i.val < (state.layout.upper.view node).val
      then node else state.nodeOf.view i := by
  simp only [refreshNode,Comp.bindCertified_val,Comp.invoke_val,SFMHandleColumn.read_val,
    Comp.pure_val,withNodeColumns,fillSFMHandleRange_view,Comp.wordSub_val]
  have he : (state.layout.lower.view node).val+
      ((state.layout.upper.view node).val-(state.layout.lower.view node).val)=(state.layout.upper.view node).val := by omega
  rw [he]

end RegisterDyadicState
end SSSP.Primitives
