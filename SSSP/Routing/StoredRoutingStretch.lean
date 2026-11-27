import SSSP.Routing.StoredCertParameters

/-! The executed stretch consists of one computed integer register.
Its real interpretation is used only in erased correctness statements. -/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure StoredRoutingStretch (G : PivotGraph) where
  pCeil : ℕ
  property : (pCeil : ℝ) = certP G

/-- Semantic decoding, never an executed integer-to-real cast. -/
def StoredRoutingStretch.val {G : PivotGraph} (s : StoredRoutingStretch G) : ℝ :=
  (s.pCeil : ℝ)

@[simp] theorem StoredRoutingStretch.pCeil_eq {G : PivotGraph} (s : StoredRoutingStretch G) :
    s.pCeil = Nat.ceil s.val := by simp [StoredRoutingStretch.val]

noncomputable def buildStoredRoutingStretch (G : PivotGraph) : Comp (StoredRoutingStretch G) :=
  Comp.bind (buildStoredCertParameters G) fun parameters =>
    let integer := Comp.emit .wordShift ((1 : ℕ) <<< parameters.exponent)
    ⟨{ pCeil := integer.val
       property := by
         change (((1 : ℕ) <<< parameters.exponent : ℕ) : ℝ) = certP G
         rw [Nat.shiftLeft_eq, Nat.one_mul, parameters.exponent_eq]
         simp only [Nat.cast_pow,Nat.cast_ofNat,certP] }, integer.trace⟩

theorem buildStoredRoutingStretch_cost (G : PivotGraph) :
    (buildStoredRoutingStretch G).cost ≤ 400*(G.t+1)*(uParam G.t)^4 := by
  unfold buildStoredRoutingStretch
  rw [Comp.bind_cost']
  change (buildStoredCertParameters G).cost+1 ≤ _
  have hc := buildStoredCertParameters_cost G
  have hp := certPExp_le G
  have hu := uParam_ge_one G.t
  have hu4 : uParam G.t ≤ (uParam G.t)^4 := by
    nlinarith [Nat.pow_le_pow_left hu 2, Nat.pow_le_pow_left hu 3]
  have ht : (uParam G.t)^4 ≤ (G.t+1)*(uParam G.t)^4 := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((uParam G.t)^4) (show 1 ≤ G.t+1 by omega)
  nlinarith
end SSSP.Routing
