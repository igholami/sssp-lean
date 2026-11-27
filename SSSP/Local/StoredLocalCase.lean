import SSSP.Local.StateGraph
import SSSP.Primitives.WordPower

/-! Execute the local case threshold as word operations. The returned words,
rather than the mathematical specifications in their certificates, are used
by the caller. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

structure StoredLocalCase (n : ℕ) where
  logSize : ℕ
  logSize_eq : logSize=L n
  blockSize : ℕ
  blockSize_eq : blockSize=localB n
  general : Bool
  general_eq : general=decide (2*(L n)^4<n)

noncomputable def buildStoredLocalCase (n : ℕ) : Comp (StoredLocalCase n) :=by
  let input:=Comp.emit .wordAdd (n+2)
  let widthCall:=Comp.emit .call ()
  let width:=wordClog input.val
  let powerCall:=Comp.emit .call ()
  let power:=wordPower width.val 4
  let twice:=Comp.emit .wordAdd (power.val+power.val)
  let large:=Comp.emit .wordCmp (decide (twice.val<n))
  have hw : width.val=L n :=wordClog_correct (n+2)
  have hp : power.val=localB n :=by
    rw [wordPower_val,hw]
    rfl
  let output : StoredLocalCase n := {
    logSize:=width.val
    logSize_eq:=hw
    blockSize:=power.val
    blockSize_eq:=hp
    general:=large.val
    general_eq:=by
      change decide (power.val+power.val<n)=_
      rw [hp]
      simp only [localB,two_mul]
      rfl }
  exact ⟨output,input.trace++widthCall.trace++width.trace++powerCall.trace++power.trace++twice.trace++large.trace++
    List.replicate 3 Op.arrayWrite⟩

theorem buildStoredLocalCase_cost (n : ℕ) :
    (buildStoredLocalCase n).cost≤1000*(n+1) :=by
  have hw : (wordClog (n+2)).val=L n :=wordClog_correct (n+2)
  have hwidth:=wordClog_cost (n+2)
  have hp:=wordPower_cost (L n) 4
  have hL : L n≤n+2 :=Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : n+2≤2^(n+2))
  have hlog : Nat.clog 2 (L n+1)≤n+3 :=by
    have h : Nat.clog 2 (L n+1)≤L n+1 :=Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega
  unfold buildStoredLocalCase
  dsimp only [Comp.emit,Comp.cost]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  change 1+1+(wordClog (n+2)).cost+1+(wordPower (wordClog (n+2)).val 4).cost+1+1+3≤_
  rw [hw]
  change (wordClog (n+2)).cost≤8*L n+4 at hwidth
  omega

end SSSP.Local
