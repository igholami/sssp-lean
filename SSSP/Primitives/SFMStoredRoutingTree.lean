import SSSP.Primitives.SFMDyadicRouting

/-! Erased geometry of the scalar routing tree, and separation transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives

namespace DyadicRoutingColumns

def CompleteTree {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (root : Fin nodes)
    (lower : ℕ) : ℕ → Prop
  | 0 => (columns.lower.view root).val=lower ∧ (columns.upper.view root).val=lower+1
  | height+1 =>
    (columns.lower.view root).val=lower ∧
    (columns.upper.view root).val=lower+2^(height+1) ∧
    (columns.left.view root).val=root.val+1 ∧
    (columns.right.view root).val=root.val+2^(height+1) ∧
    CompleteTree columns (columns.left.view root) lower height ∧
    CompleteTree columns (columns.right.view root) (lower+2^height) height

/-- Updating outside a tree's preorder interval preserves its geometry. -/
theorem CompleteTree.congr {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    {columns updated : DyadicRoutingColumns capacity nodes padded live}
    {root : Fin nodes} {lower height : ℕ} (tree : columns.CompleteTree root lower height)
    (same : ∀ i : Fin nodes,root.val ≤ i.val → i.val < root.val+(2*2^height-1) →
      updated.observe i=columns.observe i) : updated.CompleteTree root lower height := by
  induction height generalizing root lower with
  | zero =>
    have he := same root le_rfl (by simp)
    have hl := congrArg (fun p=>p.1.val) he
    have hu := congrArg (fun p=>p.2.1.val) he
    exact ⟨hl.trans tree.1,hu.trans tree.2⟩
  | succ height ih =>
    have hp : 0<2^height := Nat.two_pow_pos _
    have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
    have he := same root le_rfl (by omega)
    have hl := congrArg (fun p=>p.1.val) he
    have hu := congrArg (fun p=>p.2.1.val) he
    have hleft := congrArg (fun p=>p.2.2.1) he
    have hright := congrArg (fun p=>p.2.2.2) he
    change updated.left.view root=columns.left.view root at hleft
    change updated.right.view root=columns.right.view root at hright
    refine ⟨hl.trans tree.1,hu.trans tree.2.1,?_,?_,?_,?_⟩
    · exact (congrArg Fin.val hleft).trans tree.2.2.1
    · exact (congrArg Fin.val hright).trans tree.2.2.2.1
    · rw [hleft]
      apply ih tree.2.2.2.2.1
      intro i hi hu
      apply same i <;> have hr := tree.2.2.1 <;> omega
    · rw [hright]
      apply ih tree.2.2.2.2.2
      intro i hi hu
      apply same i <;> have hr := tree.2.2.2.1 <;> omega

/-- The actual preorder population algorithm constructs a complete routing
certificate; this is independent of any pre-existing routing cell values. -/
theorem populate_complete {capacity nodes padded : ℕ} {live : List (ScalarSpan capacity)}
    (columns : DyadicRoutingColumns capacity nodes padded live) (root : Fin nodes)
    (lower height : ℕ) (interval : lower+2^height ≤ padded)
    (room : root.val+(2*2^height-1) ≤ nodes) :
    (populate columns root lower (2^height) (Nat.two_pow_pos _) ⟨height,rfl⟩ interval room).val.CompleteTree
      root lower height := by
  induction height generalizing columns root lower with
  | zero =>
    have hr := populate_root columns root lower 1 (by omega) ⟨0,rfl⟩ (by simpa using interval) (by simpa using room)
    exact ⟨hr.1,hr.2.1⟩
  | succ height ih =>
    have hp : 0<2^height := Nat.two_pow_pos _
    have split : 2^(height+1)=2*2^height := by rw [pow_succ];omega
    have large : 1<2^(height+1) := by omega
    have hh : (2^(height+1)) >>> 1=2^height := by
      simp [Nat.shiftRight_eq_div_pow,pow_succ]
    let left : Fin nodes := ⟨root.val+1,by omega⟩
    let right : Fin nodes := ⟨root.val+2^(height+1),by omega⟩
    let low : Fin (padded+1) := ⟨lower,by omega⟩
    let high : Fin (padded+1) := ⟨lower+2^(height+1),by omega⟩
    let bounds := withBounds columns (columns.lower.write root low).val
      (columns.upper.write root high).val (SFMHandleColumn.write_span _ _ _)
      (SFMHandleColumn.write_span _ _ _)
    let branches := withChildren bounds (bounds.left.write root left).val
      (bounds.right.write root right).val (SFMHandleColumn.write_span _ _ _)
      (SFMHandleColumn.write_span _ _ _)
    have il : lower+2^height ≤ padded := by omega
    have ir : lower+2^height+2^height ≤ padded := by omega
    have rl : left.val+(2*2^height-1) ≤ nodes := by dsimp only [left];omega
    have rr : right.val+(2*2^height-1) ≤ nodes := by dsimp only [right];omega
    let afterLeft := (populate branches left lower (2^height) hp ⟨height,rfl⟩ il rl).val
    let out := (populate afterLeft right (lower+2^height) (2^height) hp ⟨height,rfl⟩ ir rr).val
    have value : (populate columns root lower (2^(height+1)) (Nat.two_pow_pos _)
        ⟨height+1,rfl⟩ interval room).val=out := by
      rw [populate]
      simp only [SSSP.Model.Comp.bindCertified_val,SSSP.Model.Comp.bind_val',
        SSSP.Model.Comp.invoke_val,SSSP.Model.Comp.branchValue_val]
      split_ifs with active
      · change (populate
          (populate branches left lower ((2^(height+1)) >>> 1) (by omega) ⟨height,hh⟩
            (by omega) (by dsimp only [left];omega)).val
          right (lower+((2^(height+1)) >>> 1)) ((2^(height+1)) >>> 1) (by omega) ⟨height,hh⟩
            (by omega) (by dsimp only [right];omega)).val=out
        simp only [hh]
        rfl
      · exact False.elim (active (decide_eq_true large))
    rw [value]
    have hr := populate_root columns root lower (2^(height+1)) (Nat.two_pow_pos _)
      ⟨height+1,rfl⟩ interval room
    rw [value] at hr
    have ids := hr.2.2 large
    have leftId : out.left.view root=left := Fin.ext ids.1
    have rightId : out.right.view root=right := Fin.ext ids.2
    refine ⟨hr.1,hr.2.1,ids.1,ids.2,?_,?_⟩
    · rw [leftId]
      apply CompleteTree.congr (ih branches left lower il rl)
      intro i hi hu
      apply populate_observe_outside afterLeft right (lower+2^height) (2^height) hp ⟨height,rfl⟩ ir rr i
      left
      dsimp only [left,right] at hi hu ⊢
      omega
    · rw [rightId]
      exact ih afterLeft right (lower+2^height) ir rr

end DyadicRoutingColumns
end SSSP.Primitives
