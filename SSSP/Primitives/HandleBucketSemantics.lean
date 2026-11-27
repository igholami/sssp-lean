import SSSP.Primitives.RetainedHandleBuckets

/-! Proof-only linked-bucket denotation. No implementation below invokes this
walk to manufacture an output or an execution-time loop budget. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedHandleBuckets
variable {capacity n k : ℕ} {live : List (ScalarSpan capacity)}

def chainFrom (b : RetainedHandleBuckets capacity n k live) (position : ℕ) : List (Fin n) :=
  if active : position<n then
    let node : Fin n:=⟨position,active⟩
    node::chainFrom b (b.link node)
  else []
termination_by n-position
decreasing_by
  have h:=b.advances ⟨position,active⟩
  have hb:=b.next_le ⟨position,active⟩
  dsimp only [link] at *
  omega

@[simp] theorem chainFrom_sentinel (b : RetainedHandleBuckets capacity n k live) :
    b.chainFrom n = [] :=by rw [chainFrom];simp

theorem chainFrom_node (b : RetainedHandleBuckets capacity n k live) (node : Fin n) :
    b.chainFrom node.val=
      node::b.chainFrom (b.link node) :=by
  rw [chainFrom]
  simp only [node.isLt,↓reduceDIte]

theorem chainFrom_length (b : RetainedHandleBuckets capacity n k live)
    (position : ℕ) (bounded : position≤n) :
    (b.chainFrom position).length≤n-position :=by
  rw [chainFrom]
  split_ifs with active
  · simp only [List.length_cons]
    have tail:=chainFrom_length b (b.link ⟨position,active⟩) (b.next_le _)
    have advances:=b.advances ⟨position,active⟩
    have bound:=b.next_le ⟨position,active⟩
    dsimp only [link] at *
    omega
  · simp only [List.length_nil]
    omega
termination_by n-position
decreasing_by
  have h:=b.advances ⟨position,active⟩
  have hb:=b.next_le ⟨position,active⟩
  dsimp only [link] at *
  omega

def chain (b : RetainedHandleBuckets capacity n k live) (key : Fin k) : List (Fin n) :=
  b.chainFrom (b.head key)

/-- Later input positions cannot see a newly inserted earlier link. -/
theorem push_chainFrom_above (getKey : Fin n→SSSP.Model.Comp (Fin k))
    (b : RetainedHandleBuckets capacity n k live) (node : Fin n)
    (lower : HeadsAbove (node.val+1) b) (position : ℕ)
    (bounded : position≤n) (above : node.val<position) :
    (push getKey b node lower).val.chainFrom position=b.chainFrom position :=by
  by_cases active : position<n
  · let current : Fin n:=⟨position,active⟩
    have different : node≠current :=by intro same;have h:=congrArg Fin.val same;dsimp [current] at h;omega
    rw [chainFrom,chainFrom]
    simp only [active,↓reduceDIte]
    have linkEq := push_link getKey b node lower current
    simp only [different,↓reduceIte] at linkEq
    change current::(push getKey b node lower).val.chainFrom
      ((push getKey b node lower).val.link current)=
        current::b.chainFrom (b.link current)
    rw [linkEq]
    congr 1
    exact push_chainFrom_above getKey b node lower (b.link current) (b.next_le current)
      (above.trans (b.advances current))
  · have same : position=n :=by omega
    subst position
    simp only [chainFrom_sentinel]
termination_by n-position
decreasing_by
  have progress:=b.advances current
  have bound:=b.next_le current
  dsimp only [current,link] at *
  omega

/-- Descending insertion prepends exactly one node to its selected bucket and
leaves every other bucket's sequence intact. -/
theorem push_chain (getKey : Fin n→SSSP.Model.Comp (Fin k))
    (b : RetainedHandleBuckets capacity n k live) (node : Fin n)
    (lower : HeadsAbove (node.val+1) b) (key : Fin k) :
    (push getKey b node lower).val.chain key=
      if (getKey node).val=key then node::b.chain key else b.chain key :=by
  unfold chain
  rw [push_head]
  by_cases selected : (getKey node).val=key
  · simp only [selected,↓reduceIte]
    rw [chainFrom_node,push_link]
    simp only [↓reduceIte]
    rw [selected]
    rw [push_chainFrom_above getKey b node lower (b.head key) (b.head_le key)]
    have h:=lower key
    omega
  · simp only [selected,↓reduceIte]
    exact push_chainFrom_above getKey b node lower (b.head key) (b.head_le key)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (lower key))
/-- The bucket sequence is the stable filter of the inserted input prefix,
followed by the bucket's previous contents. -/
theorem build_chain (getKey : Fin n→SSSP.Model.Comp (Fin k)) :
    ∀(count : ℕ) (hc : count≤n) (b : RetainedHandleBuckets capacity n k live)
      (lower : HeadsAbove count b) (key : Fin k),
      (build getKey count hc b lower).val.chain key=
        ((List.finRange n).take count).filter (fun i=>decide ((getKey i).val=key))++b.chain key :=by
  intro count
  induction count with
  | zero =>
    intro hc b lower key
    rw [build]
    simp only [SSSP.Model.Comp.bind_val',SSSP.Model.Comp.wordZeroGuard_val,
      decide_true,↓reduceDIte,SSSP.Model.Comp.pure_val,List.take_zero,List.filter_nil,List.nil_append]
  | succ count ih =>
    intro hc b lower key
    rw [build]
    simp only [SSSP.Model.Comp.bind_val',SSSP.Model.Comp.wordZeroGuard_val,
      Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,↓reduceDIte,
      SSSP.Model.Comp.bindCertified_val,SSSP.Model.Comp.emit_val,Nat.add_sub_cancel]
    have hnode : count<n :=by omega
    have hcount : count≤n :=by omega
    let after:=push getKey b ⟨count,hnode⟩ lower
    have exactTail:=ih hcount after.val (push_headsAbove getKey b ⟨count,hnode⟩ lower) key
    rw [exactTail,push_chain]
    rw [List.take_succ_eq_append_getElem (show count<(List.finRange n).length by simpa only [List.length_finRange] using hnode),
      List.filter_append]
    have entry : (List.finRange n)[count]'(by simpa only [List.length_finRange] using hnode)=⟨count,hnode⟩ :=by simp
    rw [entry]
    by_cases selected : (getKey ⟨count,hnode⟩).val=key <;>
      simp only [selected,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,List.filter_cons,List.filter_nil,
        List.append_nil,List.nil_append,List.append_assoc,List.singleton_append]

end SSSP.Primitives.RetainedHandleBuckets
