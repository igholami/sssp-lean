import SSSP.Primitives.WordClog
import SSSP.Model.Asymptotics

/-! Retain Algorithm1's two finite heap limits from counted integer logarithms. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure MSTLimits (n : ℕ) where
  B1 : ℕ
  B2 : ℕ
  B1_eq : B1=max 2 (Nat.clog 2 (L n))
  B2_eq : B2=L n

noncomputable def buildMSTLimits (n : ℕ) : Comp (MSTLimits n) :=by
  let size:=Comp.emit .arrayRead n
  let offset:=Comp.emit .wordAdd (size.val+2)
  let outer:=wordClog offset.val
  let inner:=wordClog outer.val
  let small:=Comp.emit .wordCmp (decide (inner.val<2))
  let branch:=Comp.emit .branch small.val
  let first:=if branch.val then 2 else inner.val
  have houter : outer.val=L n :=wordClog_correct (n+2)
  have hinner : inner.val=Nat.clog 2 (L n) :=by
    change (wordClog outer.val).val=_
    rw [wordClog_correct,houter]
  have hfirst : first=max 2 (Nat.clog 2 (L n)) :=by
    change (if decide (inner.val<2) then 2 else inner.val)=_
    rw [hinner]
    by_cases hh : Nat.clog 2 (L n)<2 <;>simp [hh] <;>omega
  exact ⟨⟨first,outer.val,hfirst,houter⟩,
    size.trace++offset.trace++outer.trace++inner.trace++small.trace++branch.trace++
      (Comp.emitN .arrayWrite 2 ()).trace⟩

theorem buildMSTLimits_cost (n : ℕ) :
    (buildMSTLimits n).cost≤8*L n+8*Nat.clog 2 (L n)+14 :=by
  have ho:=wordClog_cost (n+2)
  have hi:=wordClog_cost (L n)
  unfold buildMSTLimits
  simp only [Comp.cost,List.length_append]
  change 1+1+(wordClog (n+2)).cost+(wordClog (wordClog (n+2)).val).cost+1+1+2≤_
  rw [wordClog_correct]
  change 1+1+(wordClog (n+2)).cost+(wordClog (L n)).cost+1+1+2≤_
  change (wordClog (n+2)).cost≤8*L n+4 at ho
  omega

private theorem mst_clog_le_self (x : ℕ) : Nat.clog 2 x≤x :=
  Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_pow_self (by decide : 1<2)))

theorem buildMSTLimits_cost_linear (n : ℕ) (hn : 1≤n) :
    (buildMSTLimits n).cost≤40*n :=by
  have hc:=buildMSTLimits_cost n
  by_cases one : n=1
  · subst n
    have outer : L 1=2 :=by decide
    have inner : Nat.clog 2 (L 1)=1 :=by decide
    rw [inner,outer] at hc
    omega
  have ho : L n≤n+1 :=by
    apply Nat.clog_le_of_le_pow
    have h:=Nat.lt_pow_self (n:=n+1) (by decide : 1<2)
    omega
  have hi:=mst_clog_le_self (L n)
  omega

end SSSP.Primitives
