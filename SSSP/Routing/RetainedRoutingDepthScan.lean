import SSSP.Primitives.RetainedScalarGeneration
import SSSP.Model.ControlPrimitives

/-! Actual descending parent-ID depth pass for routing merge forests. Parent
codes are 0 for roots and p+1 otherwise. Increasing-parent certificates are
erased; all decisions use returned words and Boolean guards. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def IncreasingRoutingParentWords {size : ℕ} (readParent : Fin size→Comp ℕ) : Prop :=
  ∀i,(readParent i).val=0 ∨i.val+1<(readParent i).val ∧(readParent i).val≤size

noncomputable def writeRoutingDepth {capacity size : ℕ} {live : List (ScalarSpan capacity)}
    (child : Fin size) (code : ℕ) (valid : code=0 ∨child.val+1<code ∧code≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths) :
    Comp {current : RetainedScalarArray capacity ℕ size //current.span=depths.span} :=
  (Comp.wordZeroGuard code).bind fun guard=>
  if root : guard.val=true then
    let written:=writeRetainedScalar depths owned child 0
    ⟨⟨written.val,writeRetainedScalar_span _ _ _ _⟩,written.trace⟩
  else
    have positive : 0<code :=by
      by_contra not
      have zero : code=0 :=by omega
      exact root (by rw [guard.property,zero];rfl)
    have bounded : code≤size :=by
      rcases valid with zero|⟨_,bound⟩
      · omega
      · exact bound
    let parentWord:=Comp.emit .wordSub (code-1)
    let parent : Fin size:=⟨parentWord.val,by change code-1<size;omega⟩
    let parentDepth:=readRetainedScalar depths owned parent
    let nextDepth:=Comp.emit .wordAdd (parentDepth.val+1)
    let written:=writeRetainedScalar depths owned child nextDepth.val
    ⟨⟨written.val,writeRetainedScalar_span _ _ _ _⟩,
      parentWord.trace++parentDepth.trace++nextDepth.trace++written.trace⟩

noncomputable def scanRoutingDepths {capacity : ℕ} (size : ℕ)
    (readParent : Fin size→Comp ℕ) (valid : IncreasingRoutingParentWords readParent)
    {live : List (ScalarSpan capacity)} (remaining : ℕ) (bounds : remaining≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths) :
    Comp {current : RetainedScalarArray capacity ℕ size //current.span=depths.span} :=
  (Comp.wordZeroGuard remaining).bind fun guard=>
  if stopped : guard.val=true then Comp.pure ⟨depths,rfl⟩ else
    have positive : 0<remaining :=by
      by_contra not
      have zero : remaining=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let indexWord:=Comp.emit .wordSub (remaining-1)
    let child : Fin size:=⟨indexWord.val,by change remaining-1<size;omega⟩
    let code:=Comp.invoke fun _=>readParent child
    let written:=Comp.invoke fun _=>writeRoutingDepth child code.val (valid child) depths owned
    have writtenOwned : ScalarArrayOwnership live written.val.val :=by
      refine ⟨?_,owned.2⟩
      rw [written.val.property]
      exact owned.1
    let tail:=scanRoutingDepths size readParent valid indexWord.val (by change remaining-1≤size;omega)
      written.val.val writtenOwned
    ⟨⟨tail.val.val,tail.val.property.trans written.val.property⟩,
      indexWord.trace++code.trace++written.trace++[Op.call]++tail.trace⟩
termination_by remaining
decreasing_by change remaining-1<remaining;omega

end SSSP.Routing
