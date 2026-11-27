import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Model.ControlPrimitives

/-! Head/next columns for stable counting sort of scalar record handles.
The sentinel is n; every real link advances its input position, so draining a
bucket terminates without an execution-time mathematical minimum or choice. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedHandleBuckets (capacity n k : ℕ) (live : List (ScalarSpan capacity)) where
  heads : RetainedScalarArray capacity ℕ k
  next : RetainedScalarArray capacity ℕ n
  heads_owned : ScalarArrayOwnership live heads
  next_owned : ScalarArrayOwnership live next
  separate : heads.span.Disjoint next.span
  head_le : ∀i : Fin k, heads.cells[i.val]'(by rw [heads.size_eq];exact i.isLt)≤n
  next_le : ∀i : Fin n, next.cells[i.val]'(by rw [next.size_eq];exact i.isLt)≤n
  advances : ∀i : Fin n, i.val<next.cells[i.val]'(by rw [next.size_eq];exact i.isLt)

namespace RetainedHandleBuckets
variable {capacity n k : ℕ} {live : List (ScalarSpan capacity)}

abbrev head (b : RetainedHandleBuckets capacity n k live) (key : Fin k) : ℕ :=
  b.heads.cells[key.val]'(by rw [b.heads.size_eq];exact key.isLt)
abbrev link (b : RetainedHandleBuckets capacity n k live) (node : Fin n) : ℕ :=
  b.next.cells[node.val]'(by rw [b.next.size_eq];exact node.isLt)

def HeadsAbove (bound : ℕ) (b : RetainedHandleBuckets capacity n k live) : Prop :=
  ∀key,bound≤b.head key

/-- Insert one input position in its bucket. This block invokes the actual key
reader, reads the old head, and writes the two scalar pointer cells. -/
noncomputable def push (getKey : Fin n→Comp (Fin k))
    (b : RetainedHandleBuckets capacity n k live) (node : Fin n)
    (lower : HeadsAbove (node.val+1) b) : Comp (RetainedHandleBuckets capacity n k live) :=by
  let call:=Comp.emit .call ()
  let key:=getKey node
  let oldHead:=readRetainedScalar b.heads b.heads_owned key.val
  let links:=writeRetainedScalar b.next b.next_owned node oldHead.val
  let heads:=writeRetainedScalar b.heads b.heads_owned key.val node.val
  have he : oldHead.val=b.head key.val :=readRetainedScalar_val _ _ _
  let result : RetainedHandleBuckets capacity n k live := {
    heads:=heads.val
    next:=links.val
    heads_owned:=writeRetainedScalar_owned _ _ _ _
    next_owned:=writeRetainedScalar_owned _ _ _ _
    separate:=by simpa only [heads,links,writeRetainedScalar_span] using b.separate
    head_le:=by
      intro i
      rw [show heads.val=(writeRetainedScalar b.heads b.heads_owned key.val node.val).val from rfl,
        writeRetainedScalar_at]
      split_ifs
      · exact Nat.le_of_lt node.isLt
      · exact b.head_le i
    next_le:=by
      intro i
      rw [show links.val=(writeRetainedScalar b.next b.next_owned node oldHead.val).val from rfl,
        writeRetainedScalar_at]
      split_ifs
      · rw [he];exact b.head_le key.val
      · exact b.next_le i
    advances:=by
      intro i
      rw [show links.val=(writeRetainedScalar b.next b.next_owned node oldHead.val).val from rfl,
        writeRetainedScalar_at]
      split_ifs with same
      · subst i
        rw [he]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (lower key.val)
      · exact b.advances i }
  exact ⟨result,call.trace++key.trace++oldHead.trace++links.trace++heads.trace⟩

@[simp] theorem push_cost (getKey : Fin n→Comp (Fin k))
    (b : RetainedHandleBuckets capacity n k live) (node : Fin n)
    (lower : HeadsAbove (node.val+1) b) :
    (push getKey b node lower).cost=(getKey node).cost+13 :=by
  unfold push
  simp only [Comp.cost,List.length_append]
  change 1+(getKey node).cost+(readRetainedScalar b.heads b.heads_owned _).cost+
    (writeRetainedScalar b.next b.next_owned node _).cost+
    (writeRetainedScalar b.heads b.heads_owned _ _).cost=_
  rw [readRetainedScalar_cost,writeRetainedScalar_cost,writeRetainedScalar_cost]
  simp only [Comp.cost]
  omega

@[simp] theorem push_head (getKey : Fin n→Comp (Fin k))
    (b : RetainedHandleBuckets capacity n k live) (node : Fin n)
    (lower : HeadsAbove (node.val+1) b) (key : Fin k) :
    (push getKey b node lower).val.head key=
      if (getKey node).val=key then node.val else b.head key :=by
  unfold push head
  exact writeRetainedScalar_at b.heads b.heads_owned (getKey node).val key node.val

@[simp] theorem push_link (getKey : Fin n→Comp (Fin k))
    (b : RetainedHandleBuckets capacity n k live) (node : Fin n)
    (lower : HeadsAbove (node.val+1) b) (other : Fin n) :
    (push getKey b node lower).val.link other=
      if node=other then b.head (getKey node).val else b.link other :=by
  unfold push link
  rw [writeRetainedScalar_at,readRetainedScalar_val]

theorem push_headsAbove (getKey : Fin n→Comp (Fin k))
    (b : RetainedHandleBuckets capacity n k live) (node : Fin n)
    (lower : HeadsAbove (node.val+1) b) :
    HeadsAbove node.val (push getKey b node lower).val :=by
  intro key
  rw [push_head]
  split_ifs
  · exact le_rfl
  · exact (Nat.le_succ _).trans (lower key)

/-- Descending insertion consumes the actually decremented counter. Fuel tests,
dispatch, reader calls and recursive calls all appear in the trace. -/
noncomputable def build (getKey : Fin n→Comp (Fin k))
    (count : ℕ) (hc : count≤n) (b : RetainedHandleBuckets capacity n k live)
    (lower : HeadsAbove count b) : Comp (RetainedHandleBuckets capacity n k live) :=
  Comp.bind (Comp.wordZeroGuard count) fun guard=>
    if stopped : guard.val=true then Comp.pure b
    else
      have positive : count≠0 :=fun zero=>stopped (by rw [guard.property,zero];rfl)
      (Comp.emit .wordSub (count-1)).bindCertified fun position same=>
      let node : Fin n:=⟨position,by rw [same];change count-1<n;omega⟩
      have valid : HeadsAbove (node.val+1) b :=by
        intro key
        have h:=lower key
        dsimp only [node]
        rw [same,Comp.emit_val]
        omega
      (push getKey b node valid).bindCertified fun next sameNext=>
      Comp.bind (Comp.emit .call ()) fun _=>
        build getKey position (by rw [same];change count-1≤n;omega) next
          (by rw [sameNext];exact push_headsAbove getKey b node valid)
termination_by count
decreasing_by simp_all only [Comp.emit_val];omega

theorem build_spans (getKey : Fin n→Comp (Fin k)) :
    ∀(count : ℕ) (hc : count≤n) (b : RetainedHandleBuckets capacity n k live)
      (lower : HeadsAbove count b),
      (build getKey count hc b lower).val.heads.span=b.heads.span ∧
      (build getKey count hc b lower).val.next.span=b.next.span :=by
  intro count
  induction count with
  | zero =>intro hc b lower;rw [build];simp
  | succ count ih =>
    intro hc b lower
    rw [build]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,
      Bool.false_eq_true,↓reduceDIte,Comp.bindCertified_val,Comp.emit_val,Nat.add_sub_cancel]
    have step:=ih (by omega) (push getKey b ⟨count,by omega⟩ lower).val
      (push_headsAbove getKey b ⟨count,by omega⟩ lower)
    rw [step.1,step.2]
    exact ⟨rfl,rfl⟩

theorem build_cost (getKey : Fin n→Comp (Fin k)) (B : ℕ)
    (cost : ∀i,(getKey i).cost≤B) :
    ∀(count : ℕ) (hc : count≤n) (b : RetainedHandleBuckets capacity n k live)
      (lower : HeadsAbove count b), (build getKey count hc b lower).cost≤(B+17)*count+2 :=by
  intro count
  induction count with
  | zero =>intro hc b lower;rw [build];simp
  | succ count ih =>
    intro hc b lower
    rw [build]
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      Comp.bindCertified_cost,Comp.bindCertified_val,push_cost,Comp.wordZeroGuard_cost,
      Comp.wordZeroGuard_val,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,Nat.add_sub_cancel]
    have reader:=cost (⟨count,by omega⟩ : Fin n)
    have rest:=ih (by omega) (push getKey b ⟨count,by omega⟩ lower).val
      (push_headsAbove getKey b ⟨count,by omega⟩ lower)
    nlinarith

end RetainedHandleBuckets
end SSSP.Primitives
