import SSSP.Routing.RetainedRoutingDepthScan

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem writeRoutingDepth_root {capacity size : ℕ} {live : List (ScalarSpan capacity)}
    (child x : Fin size) (valid : (0:ℕ)=0 ∨child.val+1<0 ∧0≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths) :
    (writeRoutingDepth child 0 valid depths owned).val.val.cells[x.val]'(by
      rw [(writeRoutingDepth child 0 valid depths owned).val.val.size_eq];exact x.isLt)=
      if child=x then 0 else depths.cells[x.val]'(by rw [depths.size_eq];exact x.isLt) :=by
  rw [writeRoutingDepth]
  simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,writeRetainedScalar_at]

 theorem writeRoutingDepth_parent {capacity size : ℕ} {live : List (ScalarSpan capacity)}
    (child parent x : Fin size) (valid : parent.val+1=0 ∨child.val+1<parent.val+1 ∧parent.val+1≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths) :
    (writeRoutingDepth child (parent.val+1) valid depths owned).val.val.cells[x.val]'(by
      rw [(writeRoutingDepth child (parent.val+1) valid depths owned).val.val.size_eq];exact x.isLt)=
      if child=x then depths.cells[parent.val]'(by rw [depths.size_eq];exact parent.isLt)+1
      else depths.cells[x.val]'(by rw [depths.size_eq];exact x.isLt) :=by
  rw [writeRoutingDepth]
  simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
    decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel,
    readRetainedScalar_val,writeRetainedScalar_at]

 theorem writeRoutingDepth_parent_eq {capacity size : ℕ} {live : List (ScalarSpan capacity)}
    (child parent x : Fin size) (code : ℕ) (codeEq : code=parent.val+1)
    (valid : code=0 ∨child.val+1<code ∧code≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths) :
    (writeRoutingDepth child code valid depths owned).val.val.cells[x.val]'(by
      rw [(writeRoutingDepth child code valid depths owned).val.val.size_eq];exact x.isLt)=
      if child=x then depths.cells[parent.val]'(by rw [depths.size_eq];exact parent.isLt)+1
      else depths.cells[x.val]'(by rw [depths.size_eq];exact x.isLt) :=by
  subst code
  exact writeRoutingDepth_parent child parent x valid depths owned

 theorem writeRoutingDepth_preserves {capacity size : ℕ} {live : List (ScalarSpan capacity)}
    (child : Fin size) (code : ℕ) (valid : code=0 ∨child.val+1<code ∧code≤size)
    (depths : RetainedScalarArray capacity ℕ size) (owned : ScalarArrayOwnership live depths)
    (target : Fin size→ℕ) (root : code=0 →target child=0)
    (parent : ∀p : Fin size,code=p.val+1 →target child=target p+1)
    (processed : ∀i : Fin size,child.val < i.val →depths.cells[i.val]'(by rw [depths.size_eq];exact i.isLt)=target i)
    (x : Fin size) (bound : child.val≤x.val) :
    (writeRoutingDepth child code valid depths owned).val.val.cells[x.val]'(by
      rw [(writeRoutingDepth child code valid depths owned).val.val.size_eq];exact x.isLt)=target x :=by
  by_cases zero : code=0
  · subst code
    rw [writeRoutingDepth_root]
    by_cases same : child=x
    · subst x
      simp only [↓reduceIte,root rfl]
    · rw [if_neg same]
      apply processed
      have neq : child.val≠x.val :=fun eq=>same (Fin.ext eq)
      omega
  · have positive : 0<code :=by omega
    have room : code≤size :=by
      rcases valid with eq|⟨_,h⟩
      · omega
      · exact h
    let p : Fin size:=⟨code-1,by omega⟩
    have codeEq : code=p.val+1 :=by dsimp only [p];omega
    have above : child.val<p.val :=by
      rcases valid with eq|⟨h,_⟩
      · omega
      · dsimp only [p]
        omega
    have parentValue:=processed p above
    have childValue:=parent p codeEq
    rw [writeRoutingDepth_parent_eq child p x code codeEq valid depths owned]
    by_cases same : child=x
    · subst x
      simp only [↓reduceIte,parentValue]
      exact childValue.symm
    · rw [if_neg same]
      apply processed
      have neq : child.val≠x.val :=fun eq=>same (Fin.ext eq)
      omega

end SSSP.Routing
