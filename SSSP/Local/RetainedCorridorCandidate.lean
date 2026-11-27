import SSSP.Local.RetainedCorridorMaximum
import SSSP.Local.RetainedOwnerParentWeight

/-! A corridor candidate is a fixed triple of scalar registers (original edge
ID, rooted child handle, and its already-read weight). Copies and conditional selection are counted. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

structure CorridorCandidate (G : Multigraph) where
  id : Fin G.m
  child : Fin G.n
  weight : ℝ
  weight_eq : weight=G.w id

@[inline] noncomputable def copyCorridorCandidate (candidate : CorridorCandidate G) : Comp (CorridorCandidate G) :=
  (Comp.wordAdd candidate.id.val 0).bindCertified fun word word_eq=>
  (Comp.wordAdd candidate.child.val 0).bindCertified fun childWord child_eq=>
  (Comp.emit .realCopy candidate.weight).bindCertified fun weight weight_eq=>
    let id : Fin G.m:=⟨word,by rw [word_eq,Comp.wordAdd_val,Nat.add_zero];exact candidate.id.isLt⟩
    let child : Fin G.n:=⟨childWord,by rw [child_eq,Comp.wordAdd_val,Nat.add_zero];exact candidate.child.isLt⟩
    have same : id=candidate.id:=Fin.ext (by change word=candidate.id.val;rw [word_eq,Comp.wordAdd_val,Nat.add_zero])
    Comp.pure {
      id:=id
      child:=child
      weight:=weight
      weight_eq:=by rw [weight_eq,Comp.emit_val,same];exact candidate.weight_eq }

 theorem copyCorridorCandidate_cost (candidate : CorridorCandidate G) : (copyCorridorCandidate candidate).cost=3 :=by
  simp only [copyCorridorCandidate,Comp.bindCertified_cost,Comp.wordAdd_cost,Comp.emit_cost,Comp.pure_cost]

 theorem copyCorridorCandidate_val (candidate : CorridorCandidate G) : (copyCorridorCandidate candidate).val=candidate :=by
  cases candidate
  simp only [copyCorridorCandidate,Comp.bindCertified_val,Comp.wordAdd_val,Nat.add_zero,Comp.emit_val,Comp.pure_val]

@[inline] noncomputable def chooseCorridorCandidate (left right : CorridorCandidate G) : Comp (CorridorCandidate G) :=
  Comp.bind (preferCorridorRight left.weight right.weight left.id.val right.id.val) fun choose=>
  Comp.bind (Comp.branchValue choose) fun takeRight=>
    if takeRight then copyCorridorCandidate right else copyCorridorCandidate left

 theorem chooseCorridorCandidate_cost (left right : CorridorCandidate G) :
    (chooseCorridorCandidate left right).cost≤9 :=by
  have bound:=preferCorridorRight_cost left.weight right.weight left.id.val right.id.val
  unfold chooseCorridorCandidate
  simp only [Comp.bind_cost',Comp.branchValue_cost]
  split <;> rw [copyCorridorCandidate_cost] <;> omega

 theorem chooseCorridorCandidate_val (left right : CorridorCandidate G) :
    (chooseCorridorCandidate left right).val=
      if (preferCorridorRight left.weight right.weight left.id.val right.id.val).val then right else left :=by
  unfold chooseCorridorCandidate
  simp only [Comp.bind_val',Comp.branchValue_val]
  split <;> rw [copyCorridorCandidate_val]

@[inline] noncomputable def readOwnerParentCandidate {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) : Comp (CorridorCandidate G) :=
  let read:=readOwnerParentWeight input v nonroot
  let copied:=Comp.wordAdd v.val 0
  let child : Fin G.n:=⟨copied.val,by rw [Comp.wordAdd_val,Nat.add_zero];exact v.isLt⟩
  { val:={id:=read.val.1,child:=child,weight:=read.val.2,weight_eq:=readOwnerParentWeight_weight input v nonroot},
    trace:=read.trace++copied.trace }

 theorem readOwnerParentCandidate_cost {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) : (readOwnerParentCandidate input v nonroot).cost=10 :=by
  unfold readOwnerParentCandidate
  simp only [Comp.cost,List.length_append]
  change (readOwnerParentWeight input v nonroot).cost+(Comp.wordAdd v.val 0).cost=10
  rw [readOwnerParentWeight_cost,Comp.wordAdd_cost]

 theorem readOwnerParentCandidate_child {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) : (readOwnerParentCandidate input v nonroot).val.child=v :=by
  apply Fin.ext
  simp only [readOwnerParentCandidate,Comp.wordAdd_val,Nat.add_zero]

end SSSP.Local
