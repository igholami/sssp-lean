import SSSP.Primitives.RegisterDyadicOperations
import SSSP.Model.ControlPrimitives

/-! Populate a complete dyadic routing tree in preallocated scalar columns.
Node identifiers are preorder offsets. A width-w subtree occupies 2*w-1
consecutive IDs, so routing uses additions and halving shifts, not division,
logarithms, tuple addressing, or choice. Width witnesses below are erased.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

private theorem dyadic_half (width : ℕ) (power : ∃ height, width = 2 ^ height)
    (large : 1 < width) :
    width = 2 * (width >>> 1) ∧ 0 < width >>> 1 ∧ width >>> 1 < width ∧
      ∃ height, width >>> 1 = 2 ^ height := by
  rcases power with ⟨height, rfl⟩
  cases height with
  | zero => simp at large
  | succ height =>
      have hh : (2 ^ (height + 1)) >>> 1 = 2 ^ height := by
        simp [Nat.shiftRight_eq_div_pow, pow_succ]
      rw [hh]
      have hp : 0 < 2 ^ height := Nat.two_pow_pos _
      refine ⟨?_, hp, ?_, ⟨height, rfl⟩⟩ <;> simp only [pow_succ] <;> omega

namespace DyadicRoutingColumns

/-- Logical grouping of two already stored column versions. No handle changes
or stored record allocation occur; the existing spans are unchanged. -/
@[inline] def withBounds {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live)
    (lower upper : SFMHandleColumn capacity nodes (padded + 1) live)
    (hl : lower.table.span = columns.lower.table.span)
    (hu : upper.table.span = columns.upper.table.span) :
    DyadicRoutingColumns capacity nodes padded live := {
  columns with
  lower := lower
  upper := upper
  disjoint := by rw [hl, hu]; exact columns.disjoint }

@[inline] def withChildren {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live)
    (left right : SFMHandleColumn capacity nodes nodes live)
    (hl : left.table.span = columns.left.table.span)
    (hr : right.table.span = columns.right.table.span) :
    DyadicRoutingColumns capacity nodes padded live := {
  columns with
  left := left
  right := right
  disjoint := by rw [hl, hr]; exact columns.disjoint }

noncomputable def populate {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes)
    (lower width : ℕ) (positive : 0 < width) (power : ∃ height, width = 2 ^ height)
    (interval : lower + width ≤ padded) (room : node.val + (2 * width - 1) ≤ nodes) :
    Comp (DyadicRoutingColumns capacity nodes padded live) :=
  (Comp.wordAdd lower width).bindCertified fun upper hupper =>
  (Comp.invoke fun _ => columns.lower.write node ⟨lower, by omega⟩).bindCertified fun lows hlows =>
  (Comp.invoke fun _ => columns.upper.write node ⟨upper, by rw [hupper, Comp.wordAdd_val]; omega⟩).bindCertified fun highs hhighs =>
    let bounds := withBounds columns lows highs
      (by rw [hlows, Comp.invoke_val, SFMHandleColumn.write_span])
      (by rw [hhighs, Comp.invoke_val, SFMHandleColumn.write_span])
    (Comp.wordLt 1 width).bindCertified fun isInternal htest =>
    (Comp.branchValue isInternal).bindCertified fun selected hselected =>
      if active : selected = true then by
        have large : 1 < width := of_decide_eq_true
          ((htest.symm.trans hselected.symm).trans active)
        have halfFacts := dyadic_half width power large
        exact (Comp.emit .wordShift (width >>> 1)).bindCertified fun half hhalf => by
          have eh : half = width >>> 1 := hhalf
          have split : width = 2 * half := by rw [eh]; exact halfFacts.1
          have halfPositive : 0 < half := by rw [eh]; exact halfFacts.2.1
          have halfSmaller : half < width := by rw [eh]; exact halfFacts.2.2.1
          have halfPower : ∃ height, half = 2 ^ height := by rw [eh]; exact halfFacts.2.2.2
          exact (Comp.wordAdd node.val 1).bindCertified fun leftId hleft =>
            (Comp.wordAdd node.val width).bindCertified fun rightId hright =>
            (Comp.wordAdd lower half).bindCertified fun middle hmiddle => by
              have el : leftId = node.val + 1 := hleft
              have er : rightId = node.val + width := hright
              have em : middle = lower + half := hmiddle
              have hlNode : leftId < nodes := by omega
              have hrNode : rightId < nodes := by omega
              let leftNode : Fin nodes := ⟨leftId, hlNode⟩
              let rightNode : Fin nodes := ⟨rightId, hrNode⟩
              exact (Comp.invoke fun _ => bounds.left.write node leftNode).bindCertified fun lefts hlefts =>
                (Comp.invoke fun _ => bounds.right.write node rightNode).bindCertified fun rights hrights =>
                  let branches := withChildren bounds lefts rights
                    (by rw [hlefts, Comp.invoke_val, SFMHandleColumn.write_span])
                    (by rw [hrights, Comp.invoke_val, SFMHandleColumn.write_span])
                  Comp.bind (Comp.invoke fun _ => populate branches leftNode lower half halfPositive halfPower
                    (by omega) (by dsimp only [leftNode]; omega)) fun afterLeft =>
                    Comp.invoke fun _ => populate afterLeft rightNode middle half halfPositive halfPower
                      (by omega) (by dsimp only [rightNode]; omega)
      else Comp.pure bounds
termination_by width
decreasing_by all_goals omega

/-- Exact work of the complete preorder traversal. The affine form charges
all final leaf tests as well as both recursive calls at every internal node. -/
theorem populate_cost {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes)
    (lower width : ℕ) (positive : 0 < width) (power : ∃ height, width = 2 ^ height)
    (interval : lower + width ≤ padded) (room : node.val + (2 * width - 1) ≤ nodes) :
    (populate columns node lower width positive power interval room).cost = 42 * width - 29 := by
  induction width using Nat.strong_induction_on generalizing columns node lower with
  | h width ih =>
    rw [populate]
    simp only [Comp.bindCertified_cost, Comp.bind_cost', Comp.wordAdd_cost,
      Comp.invoke_cost, SFMHandleColumn.write_cost, Comp.wordLt_cost,
      Comp.branchValue_cost, Comp.branchValue_val, Comp.emit_cost]
    split_ifs with active
    · have large : 1 < width := of_decide_eq_true active
      have hf := dyadic_half width power large
      simp only [Comp.bindCertified_cost, Comp.bind_cost', Comp.wordAdd_cost,
        Comp.invoke_cost, SFMHandleColumn.write_cost, Comp.emit_cost]
      have recursive := ih (width >>> 1) hf.2.2.1
      simp only [Comp.emit_val]
      simp only [recursive]
      omega
    · have notLarge : ¬ 1 < width := by
        intro h
        exact active (decide_eq_true h)
      have hw : width = 1 := by omega
      simp only [Comp.pure_cost]
      omega

/-- Arena ownership signature; used only by separation proofs. -/
def spanSignature {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) :=
  (columns.lower.table.span, columns.upper.table.span,
    columns.left.table.span, columns.right.table.span)

theorem populate_spanSignature {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes)
    (lower width : ℕ) (positive : 0 < width) (power : ∃ height, width = 2 ^ height)
    (interval : lower + width ≤ padded) (room : node.val + (2 * width - 1) ≤ nodes) :
    (populate columns node lower width positive power interval room).val.spanSignature =
      columns.spanSignature := by
  induction width using Nat.strong_induction_on generalizing columns node lower with
  | h width ih =>
    rw [populate]
    simp only [Comp.bindCertified_val, Comp.bind_val', Comp.invoke_val,
      Comp.branchValue_val]
    split_ifs with active
    · have large : 1 < width := of_decide_eq_true active
      have hf := dyadic_half width power large
      simp only [Comp.bindCertified_val, Comp.bind_val', Comp.invoke_val]
      have recursive := ih (width >>> 1) hf.2.2.1
      simp only [Comp.emit_val]
      simp only [recursive]
      rfl
    · rfl

/-- Proof-only observation of the four scalar routing fields at a node. -/
def observe {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (i : Fin nodes) :=
  (columns.lower.view i,columns.upper.view i,columns.left.view i,columns.right.view i)

private theorem bounds_observe_other {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (node i : Fin nodes)
    (lower upper : Fin (padded+1)) (hne : node ≠ i) :
    (withBounds columns (columns.lower.write node lower).val (columns.upper.write node upper).val
      (SFMHandleColumn.write_span _ _ _) (SFMHandleColumn.write_span _ _ _)).observe i =
      columns.observe i := by
  simp only [observe,withBounds,SFMHandleColumn.write_other _ _ _ _ hne]

private theorem children_observe_other {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (node i : Fin nodes)
    (left right : Fin nodes) (hne : node ≠ i) :
    (withChildren columns (columns.left.write node left).val (columns.right.write node right).val
      (SFMHandleColumn.write_span _ _ _) (SFMHandleColumn.write_span _ _ _)).observe i =
      columns.observe i := by
  simp only [observe,withChildren,SFMHandleColumn.write_other _ _ _ _ hne]

/-- Populating a subtree changes no routing cell outside its preorder interval.
This is the separation fact used when building adjoining packed components. -/
theorem populate_observe_outside {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes)
    (lower width : ℕ) (positive : 0 < width) (power : ∃ height, width = 2 ^ height)
    (interval : lower + width ≤ padded) (room : node.val + (2 * width - 1) ≤ nodes)
    (i : Fin nodes) (outside : i.val < node.val ∨ node.val+(2*width-1) ≤ i.val) :
    (populate columns node lower width positive power interval room).val.observe i = columns.observe i := by
  induction width using Nat.strong_induction_on generalizing columns node lower with
  | h width ih =>
    have hne : node ≠ i := by intro he;have := congrArg Fin.val he;omega
    rw [populate]
    dsimp only [Comp.invoke,Comp.bind,Comp.bindCertified,Comp.emit,Comp.branchValue,
      Comp.wordAdd,Comp.wordLt]
    split_ifs with active
    · have large : 1 < width := of_decide_eq_true active
      have hf := dyadic_half width power large
      let half := width >>> 1
      have split : width = 2*half := hf.1
      have hp : 0 < half := hf.2.1
      have hs : half < width := hf.2.2.1
      have hpow : ∃ height,half=2^height := hf.2.2.2
      let left : Fin nodes := ⟨node.val+1,by omega⟩
      let right : Fin nodes := ⟨node.val+width,by omega⟩
      let low : Fin (padded+1) := ⟨lower,by omega⟩
      let high : Fin (padded+1) := ⟨lower+width,by omega⟩
      let bounds := withBounds columns (columns.lower.write node low).val
        (columns.upper.write node high).val (SFMHandleColumn.write_span _ _ _)
        (SFMHandleColumn.write_span _ _ _)
      let branches := withChildren bounds (bounds.left.write node left).val
        (bounds.right.write node right).val (SFMHandleColumn.write_span _ _ _)
        (SFMHandleColumn.write_span _ _ _)
      have il : lower+half ≤ padded := by omega
      have ir : lower+half+half ≤ padded := by omega
      have rl : left.val+(2*half-1) ≤ nodes := by dsimp only [left];omega
      have rr : right.val+(2*half-1) ≤ nodes := by dsimp only [right];omega
      let afterLeft := (populate branches left lower half hp hpow il rl).val
      change (populate afterLeft right (lower+half) half hp hpow ir rr).val.observe i = columns.observe i
      have ol : i.val < left.val ∨ left.val+(2*half-1) ≤ i.val := by
        dsimp only [left];omega
      have oRight : i.val < right.val ∨ right.val+(2*half-1) ≤ i.val := by
        dsimp only [right];omega
      calc
        _ = afterLeft.observe i := ih half hs afterLeft right (lower+half) hp hpow ir rr oRight
        _ = branches.observe i := ih half hs branches left lower hp hpow il rl ol
        _ = bounds.observe i := children_observe_other bounds node i left right hne
        _ = columns.observe i := bounds_observe_other columns node i low high hne
    · change (withBounds columns (columns.lower.write node ⟨lower,by omega⟩).val
        (columns.upper.write node ⟨lower+width,by omega⟩).val
        (SFMHandleColumn.write_span _ _ _) (SFMHandleColumn.write_span _ _ _)).observe i = columns.observe i
      exact bounds_observe_other columns node i _ _ hne

/-- Values physically stored at a populated subtree root. -/
theorem populate_root {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (node : Fin nodes)
    (lower width : ℕ) (positive : 0 < width) (power : ∃ height,width=2^height)
    (interval : lower+width ≤ padded) (room : node.val+(2*width-1) ≤ nodes) :
    let out := (populate columns node lower width positive power interval room).val
    (out.lower.view node).val=lower ∧ (out.upper.view node).val=lower+width ∧
      (1<width → (out.left.view node).val=node.val+1 ∧ (out.right.view node).val=node.val+width) := by
  dsimp only
  rw [populate]
  dsimp only [Comp.invoke,Comp.bind,Comp.bindCertified,Comp.emit,Comp.branchValue,
    Comp.wordAdd,Comp.wordLt]
  split_ifs with active
  · have large : 1<width := of_decide_eq_true active
    have hf := dyadic_half width power large
    let half := width >>> 1
    have split : width=2*half := hf.1
    have hp : 0<half := hf.2.1
    have hpow : ∃ h,half=2^h := hf.2.2.2
    let left : Fin nodes := ⟨node.val+1,by omega⟩
    let right : Fin nodes := ⟨node.val+width,by omega⟩
    let low : Fin (padded+1) := ⟨lower,by omega⟩
    let high : Fin (padded+1) := ⟨lower+width,by omega⟩
    let bounds := withBounds columns (columns.lower.write node low).val
      (columns.upper.write node high).val (SFMHandleColumn.write_span _ _ _)
      (SFMHandleColumn.write_span _ _ _)
    let branches := withChildren bounds (bounds.left.write node left).val
      (bounds.right.write node right).val (SFMHandleColumn.write_span _ _ _)
      (SFMHandleColumn.write_span _ _ _)
    have il : lower+half ≤ padded := by omega
    have ir : lower+half+half ≤ padded := by omega
    have rl : left.val+(2*half-1) ≤ nodes := by dsimp only [left];omega
    have rr : right.val+(2*half-1) ≤ nodes := by dsimp only [right];omega
    let afterLeft := (populate branches left lower half hp hpow il rl).val
    let out := (populate afterLeft right (lower+half) half hp hpow ir rr).val
    change (out.lower.view node).val=lower ∧ (out.upper.view node).val=lower+width ∧
      (1<width → (out.left.view node).val=node.val+1 ∧ (out.right.view node).val=node.val+width)
    have leftOutside : node.val < left.val ∨ left.val+(2*half-1) ≤ node.val := by
      left;dsimp only [left];omega
    have rightOutside : node.val < right.val ∨ right.val+(2*half-1) ≤ node.val := by
      left;dsimp only [right];omega
    have he : out.observe node = branches.observe node :=
      (populate_observe_outside afterLeft right (lower+half) half hp hpow ir rr node rightOutside).trans
        (populate_observe_outside branches left lower half hp hpow il rl node leftOutside)
    have hlow := congrArg (fun p => p.1.val) he
    have hhigh := congrArg (fun p => p.2.1.val) he
    have hleft := congrArg (fun p => p.2.2.1.val) he
    have hright := congrArg (fun p => p.2.2.2.val) he
    simp only [observe,branches,withChildren,bounds,withBounds,SFMHandleColumn.write_same] at hlow hhigh hleft hright
    exact ⟨hlow,hhigh,fun _=>⟨hleft,hright⟩⟩
  · change
      (((columns.lower.write node ⟨lower,by omega⟩).val.view node).val=lower) ∧
      (((columns.upper.write node ⟨lower+width,by omega⟩).val.view node).val=lower+width) ∧ _
    rw [SFMHandleColumn.write_same,SFMHandleColumn.write_same]
    refine ⟨rfl,rfl,?_⟩
    intro large
    exact False.elim (active (decide_eq_true large))

end DyadicRoutingColumns
end SSSP.Primitives
