import SSSP.Outer.PreparedOuterEventClassification
import SSSP.Outer.OuterHierarchyBounds

/-! The actual retained-minimum classifier has the required outer iterated-log
cost, using its implementation bound and the paper's scale-factor estimates. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical

theorem outerNamedEventSearch_log_bound {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) :
    let logF := Nat.clog 2 (outerFNat D cert + 2) + 1
    Nat.clog 2 (5 * outerFExp D cert + 3) ≤ 3 + Nat.clog 2 (logF + 2) := by
  intro logF
  have he := outerFExp_lt_logF D cert
  have hm := Nat.clog_mono_right 2 (show 5*outerFExp D cert+3 ≤ 8*(logF+2) by
    dsimp only [logF]; omega)
  exact hm.trans (clog_mul_pow_le 8 (logF+2) 3 (by decide))

theorem buildPreparedOuterMinimumClasses_cost_log {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
    {hmst : T.IsMST} (p : OuterGridPreparation D cert hmst) :
    let logF := Nat.clog 2 (outerFNat D cert + 2) + 1
    (buildPreparedOuterMinimumClasses p).cost ≤ 700 * G.n * (Nat.clog 2 (logF+2)+1) := by
  intro logF
  have hc := buildPreparedOuterMinimumClasses_cost p
  have hl := outerNamedEventSearch_log_bound D cert
  have hn := outer_numBlocks_le D cert hmst
  have hfactor : 40+32*(Nat.clog 2 (5*outerFExp D cert+3)+1) ≤
      175*(Nat.clog 2 (logF+2)+1) := by
    change Nat.clog 2 (5*outerFExp D cert+3) ≤ 3+Nat.clog 2 (logF+2) at hl
    omega
  calc
    _ ≤ (40+32*(Nat.clog 2 (5*outerFExp D cert+3)+1)) *
        (outerRadialParams D cert hmst).numBlocks := hc
    _ ≤ (175*(Nat.clog 2 (logF+2)+1)) * (4*G.n) := Nat.mul_le_mul hfactor hn
    _ = _ := by ring

theorem buildPreparedOuterMinimumClasses_cost_le {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {D : OwnerDecomp G T ((L G.n)^64)} {cert : RouteCertificate (projectedPivotGraph D)}
    {hmst : T.IsMST} (p : OuterGridPreparation D cert hmst)
    (C_P d_P : ℕ) (hCP : 1 ≤ C_P) (hdP : 1 ≤ d_P)
    (hP : cert.P ≤ (C_P : ℝ) * (L G.n : ℝ)^d_P) :
    ((buildPreparedOuterMinimumClasses p).cost : ℝ) ≤
      700 * (20 + Real.logb 2 ((220+d_P+Nat.clog 2 (C_P+2) : ℕ) : ℝ)) *
        ((G.n : ℝ) * tau G.n) := by
  have hc : ((buildPreparedOuterMinimumClasses p).cost : ℝ) ≤
      700 * (G.n : ℝ) * ((Nat.clog 2 (Nat.clog 2 (outerFNat D cert+2)+1+2)+1 : ℕ) : ℝ) := by
    exact_mod_cast buildPreparedOuterMinimumClasses_cost_log p
  have hl := (outer_logF_bounds D cert C_P d_P hCP hdP hP).2
  have hh := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 700*(G.n : ℝ) by positivity)
  nlinarith

end SSSP.Outer
