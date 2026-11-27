import SSSP.Routing.RetainedRoutingDepthCorrect
import SSSP.Primitives.RetainedTreeSource

/-! Erased forest equations for the actual cached-size depth pass. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 def routingSizedParent {n size : ℕ} (readParent : Fin n→Comp ℕ) (sizeEq : size=n)
    (i : Fin size) : Comp ℕ :=readParent (Fin.cast sizeEq i)

 theorem routingSizedParent_valid {n size : ℕ} (F : RootedForest n) (readParent : Fin n→Comp ℕ)
    (sizeEq : size=n) (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    (increasing : ∀i p,F.parent i=some p →i.val<p.val) :
    IncreasingRoutingParentWords (routingSizedParent readParent sizeEq) :=by
  intro i
  let x:=Fin.cast sizeEq i
  cases hp : F.parent x with
  | none=>
    left
    exact (parentEq x).trans (by rw [hp];rfl)
  | some p=>
    have code : (routingSizedParent readParent sizeEq i).val=p.val+1 :=
      (parentEq x).trans (by rw [hp];rfl)
    right
    rw [code]
    have above:=increasing x p hp
    have same : x.val=i.val :=rfl
    constructor
    · omega
    · have bound:=p.isLt
      omega

 theorem routingSizedParent_root {n size : ℕ} (F : RootedForest n) (readParent : Fin n→Comp ℕ)
    (sizeEq : size=n) (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    (i : Fin size) (zero : (routingSizedParent readParent sizeEq i).val=0) :
    F.depth (Fin.cast sizeEq i)=0 :=by
  let x:=Fin.cast sizeEq i
  have codeEq:=parentEq x
  cases hp : F.parent x with
  | none=>exact F.depth_root x hp
  | some p=>
    have impossible : p.val+1=0 :=by
      change (readParent x).val=0 at zero
      rwa [codeEq,hp,encodedTreeParent] at zero
    omega

 theorem routingSizedParent_parent {n size : ℕ} (F : RootedForest n) (readParent : Fin n→Comp ℕ)
    (sizeEq : size=n) (parentEq : ∀i,(readParent i).val=encodedTreeParent (F.parent i))
    (i p : Fin size) (code : (routingSizedParent readParent sizeEq i).val=p.val+1) :
    F.depth (Fin.cast sizeEq i)=F.depth (Fin.cast sizeEq p)+1 :=by
  let x:=Fin.cast sizeEq i
  let y:=Fin.cast sizeEq p
  have codeEq:=parentEq x
  cases hp : F.parent x with
  | none=>
    have impossible : (0:ℕ)=p.val+1 :=by
      change (readParent x).val=p.val+1 at code
      rwa [codeEq,hp,encodedTreeParent] at code
    omega
  | some q=>
    have values : q.val=p.val :=by
      change (readParent x).val=p.val+1 at code
      rw [codeEq,hp,encodedTreeParent] at code
      omega
    have same : q=y :=Fin.ext values
    simpa only [same] using F.depth_parent x q hp

end SSSP.Routing
