import SSSP.Primitives.RetainedScalarArray
import SSSP.Model.ControlPrimitives

/-! One forward merge choice from two already sorted disjoint index ranges.
Both exhaustion tests and the real comparison feed returned branch values.
Only current scalar registers and owned source-cell reads are used. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RealMergeChoice (n left mid right stop : ℕ) where
  row : Fin n
  nextLeft : ℕ
  nextRight : ℕ
  left_bounds : left≤nextLeft ∧nextLeft≤mid
  right_bounds : right≤nextRight ∧nextRight≤stop
  progress : (mid-nextLeft)+(stop-nextRight)+1=(mid-left)+(stop-right)

noncomputable def chooseRealMergeHead {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (owned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (left mid right stop : ℕ)
    (leftBound : left≤mid) (midBound : mid≤right) (rightBound : right≤stop) (stopBound : stop≤n)
    (nonempty : left<mid ∨right<stop) : Comp (RealMergeChoice n left mid right stop) :=by
  let leftTest:=Comp.emit .wordCmp (decide (left=mid))
  let leftBranch:=Comp.emit .branch leftTest.val
  let run : Comp (RealMergeChoice n left mid right stop) :=if emptyLeft : leftBranch.val=true then
    have leftEq : left=mid :=by simpa only [leftBranch,leftTest,Comp.emit_val,decide_eq_true_eq] using emptyLeft
    let handle:=readRetainedScalar source owned ⟨right,by omega⟩
    let next:=Comp.emit .wordAdd (right+1)
    ⟨{row:=handle.val,nextLeft:=left,nextRight:=next.val,
      left_bounds:=⟨le_rfl,leftBound⟩,right_bounds:=by change right≤right+1 ∧right+1≤stop;omega,
      progress:=by change (mid-left)+(stop-(right+1))+1=(mid-left)+(stop-right);omega},
      handle.trace++next.trace⟩
  else by
    have leftLess : left<mid :=by
      have ne : left≠mid :=by intro eq;apply emptyLeft;simp only [leftBranch,leftTest,Comp.emit_val,eq,decide_true]
      omega
    let rightTest:=Comp.emit .wordCmp (decide (right=stop))
    let rightBranch:=Comp.emit .branch rightTest.val
    let selected : Comp (RealMergeChoice n left mid right stop) :=if emptyRight : rightBranch.val=true then
      let handle:=readRetainedScalar source owned ⟨left,by omega⟩
      let next:=Comp.emit .wordAdd (left+1)
      ⟨{row:=handle.val,nextLeft:=next.val,nextRight:=right,
        left_bounds:=by change left≤left+1 ∧left+1≤mid;omega,right_bounds:=⟨le_rfl,rightBound⟩,
        progress:=by change (mid-(left+1))+(stop-right)+1=(mid-left)+(stop-right);omega},
        handle.trace++next.trace⟩
    else by
      have rightLess : right<stop :=by
        have ne : right≠stop :=by intro eq;apply emptyRight;simp only [rightBranch,rightTest,Comp.emit_val,eq,decide_true]
        omega
      let a:=readRetainedScalar source owned ⟨left,by omega⟩
      let b:=readRetainedScalar source owned ⟨right,by omega⟩
      let wa:=Comp.invoke fun _=>readWeight a.val
      let wb:=Comp.invoke fun _=>readWeight b.val
      let compared:=Comp.realLe wa.val wb.val
      let chosen:=Comp.emit .branch compared.val
      let result : Comp (RealMergeChoice n left mid right stop) :=if chooseLeft : chosen.val=true then
        let next:=Comp.emit .wordAdd (left+1)
        ⟨{row:=a.val,nextLeft:=next.val,nextRight:=right,
          left_bounds:=by change left≤left+1 ∧left+1≤mid;omega,right_bounds:=⟨le_rfl,rightBound⟩,
          progress:=by change (mid-(left+1))+(stop-right)+1=(mid-left)+(stop-right);omega},next.trace⟩
      else
        let next:=Comp.emit .wordAdd (right+1)
        ⟨{row:=b.val,nextLeft:=left,nextRight:=next.val,
          left_bounds:=⟨le_rfl,leftBound⟩,right_bounds:=by change right≤right+1 ∧right+1≤stop;omega,
          progress:=by change (mid-left)+(stop-(right+1))+1=(mid-left)+(stop-right);omega},next.trace⟩
      exact ⟨result.val,a.trace++b.trace++wa.trace++wb.trace++compared.trace++chosen.trace++result.trace⟩
    exact ⟨selected.val,rightTest.trace++rightBranch.trace++selected.trace⟩
  exact ⟨run.val,leftTest.trace++leftBranch.trace++run.trace⟩


theorem chooseRealMergeHead_cost {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (source : RetainedScalarArray capacity (Fin n) n) (owned : ScalarArrayOwnership live source)
    (readWeight : Fin n→Comp ℝ) (left mid right stop : ℕ)
    (leftBound : left≤mid) (midBound : mid≤right) (rightBound : right≤stop) (stopBound : stop≤n)
    (nonempty : left<mid ∨right<stop) (B : ℕ) (body : ∀row,(readWeight row).cost≤B) :
    (chooseRealMergeHead source owned readWeight left mid right stop leftBound midBound rightBound stopBound nonempty).cost≤
      2*B+17 :=by
  unfold chooseRealMergeHead
  dsimp only [id]
  split_ifs
  all_goals simp only [Comp.cost,List.length_append,Comp.emit,readRetainedScalar,Comp.invoke_trace,
    Comp.realLe,List.length_cons,List.length_nil]
  all_goals simp only [Comp.cost] at body
  all_goals grind only

end SSSP.Routing
