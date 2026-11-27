import SSSP.Routing.RouteCertificates
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem routingDictionary_cost_le (G : PivotGraph) (weights : List ℝ)
    (positive : 1≤G.t) (lengthBound : weights.length≤3500*G.t*(uParam G.t)^2) :
    (buildDictionary weights).cost≤200000*(G.t*(uParam G.t)^4) := by
  have hu : 1≤uParam G.t := uParam_ge_one G.t
  have hdict_c := (buildDictionary_spec weights).2.2.2
  have hclog_le : Nat.clog 2 (weights.length + 2) ≤ 16 * uParam G.t := by
    have hu_pow : uParam G.t ≤ 2 ^ uParam G.t := Nat.le_of_lt Nat.lt_two_pow_self
    have ht_pow : G.t + 2 ≤ 2 ^ uParam G.t := Nat.le_pow_clog (by norm_num) (G.t + 2)
    have h1 : weights.length + 2 ≤ 2 ^ (16 * uParam G.t) := by
      have h3502 : 3500 * G.t * (uParam G.t) ^ 2 + 2 ≤ 2 ^ 12 * (G.t * (uParam G.t) ^ 2) := by
        have : 1 ≤ G.t * (uParam G.t) ^ 2 := Nat.mul_pos (by omega) (by positivity)
        have : 2 ^ 12 = 4096 := by norm_num
        have : 3500 * G.t * (uParam G.t) ^ 2 = 3500 * (G.t * (uParam G.t) ^ 2) := by ring
        omega
      have h2 : G.t * (uParam G.t) ^ 2 ≤ 2 ^ (3 * uParam G.t) := by
        calc G.t * (uParam G.t) ^ 2
            ≤ (2 ^ uParam G.t) * (2 ^ uParam G.t) ^ 2 :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hu_pow 2)
          _ = 2 ^ (3 * uParam G.t) := by rw [← pow_mul, ← pow_add]; ring_nf
      have h3 : 2 ^ 12 * 2 ^ (3 * uParam G.t) = 2 ^ (12 + 3 * uParam G.t) := (pow_add 2 _ _).symm
      have h4 : 2 ^ (12 + 3 * uParam G.t) ≤ 2 ^ (16 * uParam G.t) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      calc weights.length + 2
          ≤ 3500 * G.t * (uParam G.t) ^ 2 + 2 := Nat.add_le_add_right lengthBound 2
        _ ≤ 2 ^ 12 * (G.t * (uParam G.t) ^ 2) := h3502
        _ ≤ 2 ^ 12 * 2 ^ (3 * uParam G.t) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (12 + 3 * uParam G.t) := h3
        _ ≤ 2 ^ (16 * uParam G.t) := h4
    exact Nat.clog_le_of_le_pow h1
  have hnat : (buildDictionary weights).cost + 2 * G.M ≤
      2 * G.M + 200000 * (G.t * (uParam G.t) ^ 4) := by
    have h1 : (3 * Nat.clog 2 (weights.length + 2) + 4) * weights.length ≤
        (52 * uParam G.t) * (3500 * G.t * (uParam G.t) ^ 2) :=
      Nat.mul_le_mul (by omega) lengthBound
    have h2 : (52 * uParam G.t) * (3500 * G.t * (uParam G.t) ^ 2) =
        182000 * (G.t * (uParam G.t) ^ 3) := by ring
    have h3 : G.t * (uParam G.t) ^ 3 ≤ G.t * (uParam G.t) ^ 4 :=
      Nat.mul_le_mul_left G.t (Nat.pow_le_pow_right (by omega) (by norm_num))
    omega
  omega
end SSSP.Routing
