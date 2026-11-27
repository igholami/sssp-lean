import SSSP.Routing.PivotDedup
import SSSP.Primitives.WordClog

/-! Executed word arithmetic for the routing stretch exponent. Products use repeated
addition; logarithms use the counted comparison/doubling implementation. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def routingWordScale (a : ℕ) : ℕ → ℕ → Comp ℕ
  | 0, acc => ⟨acc,[.wordCmp,.branch]⟩
  | k+1, acc =>
      let next := Comp.emit .wordAdd (acc+a)
      let remaining := Comp.emit .wordSub k
      let call :=Comp.emit .call ()
      let run := routingWordScale a remaining.val next.val
      ⟨run.val,[.wordCmp,.branch]++next.trace++remaining.trace++call.trace++run.trace⟩

theorem routingWordScale_val (a k acc : ℕ) :
    (routingWordScale a k acc).val = acc+k*a := by
  induction k generalizing acc with
  | zero => simp [routingWordScale]
  | succ k ih =>
      change (routingWordScale a k (acc+a)).val = _
      rw [ih]
      ring

theorem routingWordScale_cost (a k acc : ℕ) :
    (routingWordScale a k acc).cost = 5*k+2 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
      simp only [routingWordScale,Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.emit]
      change 2+1+1+1+(routingWordScale a k (acc+a)).cost = _
      rw [ih]
      omega

structure StoredCertParameters (G : PivotGraph) where
  u : ℕ
  u_eq : u = uParam G.t
  exponent : ℕ
  exponent_eq : exponent = certPExp G

noncomputable def buildStoredCertParameters (G : PivotGraph) : Comp (StoredCertParameters G) :=
  let input := Comp.emit .wordAdd (G.t+2)
  let u := wordClog input.val
  let fourU := Comp.emit .wordShift (u.val <<< 2)
  let group := Comp.emit .wordAdd (fourU.val+3)
  let square := routingWordScale u.val u.val 0
  let product := routingWordScale square.val group.val 0
  let polynomial := Comp.emit .wordShift (product.val <<< 11)
  let exponent := wordClog polynomial.val
  have hu : u.val = uParam G.t := wordClog_correct _
  have hg : group.val = g G.t := by
    change (u.val <<< 2)+3 = _
    rw [Nat.shiftLeft_eq,hu]
    unfold g uParam
    ring
  have hs : square.val = (uParam G.t)^2 := by
    simp only [square,routingWordScale_val,Nat.zero_add,hu,pow_two]
  have hp : polynomial.val = 8*256*g G.t*(uParam G.t)^2 := by
    change (product.val <<< 11) = _
    simp only [product,routingWordScale_val,Nat.zero_add,hg,hs,Nat.shiftLeft_eq]
    norm_num
    ring
  let output : StoredCertParameters G := {
    u := u.val
    u_eq := hu
    exponent := exponent.val
    exponent_eq := by simp only [exponent,wordClog_correct,hp,certPExp] }
  ⟨output,input.trace++u.trace++fourU.trace++group.trace++square.trace++product.trace++
    polynomial.trace++exponent.trace⟩

theorem buildStoredCertParameters_cost (G : PivotGraph) :
    (buildStoredCertParameters G).cost ≤ 34*uParam G.t+8*certPExp G+40 := by
  unfold buildStoredCertParameters
  simp only [Comp.cost,List.length_append,Comp.emit, List.length_singleton]
  change 1+(wordClog (G.t+2)).cost+1+1+
    (routingWordScale (wordClog (G.t+2)).val (wordClog (G.t+2)).val 0).cost+
    (routingWordScale (routingWordScale (wordClog (G.t+2)).val (wordClog (G.t+2)).val 0).val
      (((wordClog (G.t+2)).val <<< 2)+3) 0).cost+1+
    (wordClog _).cost ≤ _
  rw [routingWordScale_cost,routingWordScale_cost]
  have hu := wordClog_cost (G.t+2)
  have hp := wordClog_cost (8*256*g G.t*(uParam G.t)^2)
  simp only [wordClog_correct,routingWordScale_val,Nat.zero_add,Nat.shiftLeft_eq] at *
  -- The second product multiplies u² by g, then shifts by eleven.
  have poly : (((Nat.clog 2 (G.t+2)*2^2+3)*
      (Nat.clog 2 (G.t+2)*Nat.clog 2 (G.t+2)))*2^11) =
      8*256*g G.t*(uParam G.t)^2 := by unfold g uParam; ring
  rw [poly]
  simp only [uParam,certPExp] at *
  norm_num only [Nat.reducePow,Nat.reduceMul] at *
  omega
end SSSP.Routing
