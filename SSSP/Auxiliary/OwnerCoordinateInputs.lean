import SSSP.Auxiliary.CompanionRadiusPullback
import SSSP.Auxiliary.AuxVertexPacking
import SSSP.Auxiliary.PhysicalRadiusFingerSweep
import SSSP.Model.Asymptotics

/-! Traced construction of the remaining auxiliary input arrays consumed by the
Algorithm 7 owner-coordinate preprocessing: auxiliary root radii pulled back
from the returned owner radius arrays, and the original-to-auxiliary vertex
projection array. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Auxiliary root radii `R_x` and `r_x`, read from the owner radius arrays of
the returned decomposition through the retained auxiliary vertex cache. -/
noncomputable def buildAuxiliaryRootRadii (vertices : AuxVertexPacking D) :
    Comp {radii : (Fin (auxGraph D cert).n → ℝ) × (Fin (auxGraph D cert).n → ℝ) //
      (∀x,radii.1 x=auxR D cert x) ∧ ∀x,radii.2 x=auxr D cert x} := by
  let run := pullbackRadiusLoop vertices.readOriginal D.radiusDist D.radiusMax
    (List.finRange (auxGraph D cert).n)
  have hv := fun x => pullbackRadiusLoop_val vertices.readOriginal D.radiusDist D.radiusMax
    _ x (List.mem_finRange x)
  have hnone : ∀ x, (vertices.readOriginal x).val = none → x = auxRoot D cert := by
    intro x hx
    by_contra hne
    have h := vertices.readOriginal_nonroot x hne
    rw [h] at hx
    cases hx
  have hR : ∀ x, run.val.1 x = auxR D cert x := by
    intro x
    refine ((hv x).1).trans ?_
    cases hp : (vertices.readOriginal x).val with
    | none => simp only [hnone x hp,auxR_root]
    | some v =>
      have hx := vertices.readOriginal_spec x v hp
      change D.R v = _
      rw [← hx,auxR_auxProj]
  have hr : ∀ x, run.val.2 x = auxr D cert x := by
    intro x
    refine ((hv x).2).trans ?_
    cases hp : (vertices.readOriginal x).val with
    | none => simp only [hnone x hp,auxr_root]
    | some v =>
      have hx := vertices.readOriginal_spec x v hp
      change D.r v = _
      rw [← hx,auxr_auxProj]
  exact {val := ⟨run.val,hR,hr⟩,trace := run.trace}

theorem buildAuxiliaryRootRadii_cost (vertices : AuxVertexPacking D) :
    (buildAuxiliaryRootRadii D cert vertices).cost ≤ 10*(auxGraph D cert).n+1 := by
  have h := pullbackRadiusLoop_cost vertices.readOriginal D.radiusDist D.radiusMax
    (List.finRange (auxGraph D cert).n) 3 vertices.readOriginal_cost
  have hl : (List.finRange (auxGraph D cert).n).length = (auxGraph D cert).n := List.length_finRange
  change (pullbackRadiusLoop vertices.readOriginal D.radiusDist D.radiusMax
    (List.finRange (auxGraph D cert).n)).cost ≤ _
  change _ ≤ 1+2*(auxGraph D cert).n+(3+5)*(List.finRange (auxGraph D cert).n).length at h
  rw [hl] at h
  omega

/-- Write the projection of every original vertex into one array. -/
noncomputable def projectionLoop (vertices : AuxVertexPacking D) :
    List (Fin G.n) → (Fin G.n → Fin (auxN D)) → Comp (Fin G.n → Fin (auxN D))
  | [], out => Comp.pure out
  | v :: vs, out =>
      Comp.bind (vertices.readProjection v) fun x =>
        Comp.bind (Comp.emit .arrayWrite (Function.update out v x.val)) fun next =>
          projectionLoop vertices vs next

theorem projectionLoop_val (vertices : AuxVertexPacking D) (vs : List (Fin G.n))
    (out : Fin G.n → Fin (auxN D))
    (hout : ∀ v, v ∉ vs → out v = auxProj D v) :
    ∀ v, (projectionLoop D vertices vs out).val v = auxProj D v := by
  induction vs generalizing out with
  | nil => intro v; exact hout v (by simp)
  | cons w ws ih =>
      simp only [projectionLoop,Comp.bind_val',Comp.emit_val]
      apply ih
      intro v hv
      by_cases he : v = w
      · subst v
        rw [Function.update_self]
        exact (vertices.readProjection w).val.property
      · rw [Function.update_of_ne he]
        exact hout v (by simp [he,hv])

theorem projectionLoop_cost (vertices : AuxVertexPacking D) (vs : List (Fin G.n))
    (out : Fin G.n → Fin (auxN D)) :
    (projectionLoop D vertices vs out).cost ≤ 4*vs.length := by
  induction vs generalizing out with
  | nil => simp [projectionLoop]
  | cons w ws ih =>
      simp only [projectionLoop,Comp.bind_cost',Comp.emit_cost,List.length_cons]
      have h1 := vertices.readProjection_cost w
      have h2 := ih (Function.update out w (vertices.readProjection w).val.val)
      simp only [Comp.emit_val] at h2 ⊢
      omega

/-- The original-vertex projection array `v ↦ π(v)` computed from the
retained packed vertex index. -/
noncomputable def buildAuxProjectionArray (vertices : AuxVertexPacking D) :
    Comp {projection : Fin G.n → Fin (auxGraph D cert).n // ∀ v, projection v = auxProj D v} :=
  let run := Comp.bind (Comp.emitN .arrayWrite G.n (fun _ : Fin G.n => rootA D)) fun init =>
    projectionLoop D vertices (List.finRange G.n) init
  have hrun : ∀ v, run.val v = auxProj D v := by
    intro v
    simp only [run,Comp.bind_val',Comp.emitN_val]
    exact projectionLoop_val D vertices _ _ (fun w hw => False.elim (hw (List.mem_finRange w))) v
  ⟨⟨run.val,hrun⟩,run.trace⟩

theorem buildAuxProjectionArray_cost (vertices : AuxVertexPacking D) :
    (buildAuxProjectionArray D cert vertices).cost ≤ 5*G.n := by
  have h := projectionLoop_cost D vertices (List.finRange G.n) (fun _ => rootA D)
  simp only [List.length_finRange] at h
  change (Comp.bind (Comp.emitN .arrayWrite G.n (fun _ : Fin G.n => rootA D)) fun init =>
    projectionLoop D vertices (List.finRange G.n) init).cost ≤ _
  rw [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  omega

end SSSP.Auxiliary

namespace SSSP.Auxiliary
open SSSP.Model

private theorem clog_two_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

/-- The radius-search jump parameter for the hop bound `h = L(k)^64 + 1`. -/
theorem physicalRadiusJump_le (k : ℕ) :
    Nat.clog 2 (16*((L k)^64+1)+2) ≤ 64*Nat.clog 2 (L k+2)+5 := by
  apply Nat.clog_le_of_le_pow
  set l := Nat.clog 2 (L k+2)
  have hl : L k+2 ≤ 2^l := Nat.le_pow_clog (by norm_num) _
  have hL : (L k)^64 ≤ 2^(64*l) := by
    calc (L k)^64 ≤ (2^l)^64 := Nat.pow_le_pow_left (by omega) 64
      _ = 2^(64*l) := by rw [← pow_mul, mul_comm]
  have hl1 : l ≠ 0 := by
    intro h0
    rw [h0] at hl
    have := L_ge_one k
    simp at hl
  have h2 : 2 ≤ 2^(64*l) := Nat.one_lt_two_pow (by omega)
  have he : 2^(64*l+5) = 2^(64*l)*32 := by rw [pow_add]; norm_num
  rw [he]
  omega

theorem physicalRadiusJump_le_linear (k : ℕ) :
    Nat.clog 2 (16*((L k)^64+1)+2) ≤ 64*k+261 := by
  have h := physicalRadiusJump_le k
  have h1 := clog_two_le_self (L k+2)
  have h2 : L k ≤ k+2 := clog_two_le_self (k+2)
  omega

/-- The per-vertex finger-search charge is `O(τ(k))`. -/
theorem physicalRadiusFingerCharge_le_tau (k : ℕ) :
    (physicalRadiusFingerCharge (Nat.clog 2 (16*((L k)^64+1)+2)) : ℝ) ≤ 700*tau k := by
  set j := Nat.clog 2 (16*((L k)^64+1)+2)
  set l := Nat.clog 2 (L k+2)
  set c := Nat.clog 2 (l+2)
  have hj : j ≤ 64*l+5 := physicalRadiusJump_le k
  have hc : l+2 ≤ 2^c := Nat.le_pow_clog (by norm_num) _
  have hbig : 2*(j+8)+2 ≤ 2^(7+c) := by
    rw [pow_add]; norm_num; omega
  have h1 : Nat.clog 2 (2*(j+2)+2) ≤ 7+c :=
    Nat.clog_le_of_le_pow (le_trans (by omega) hbig)
  have h2 : Nat.clog 2 (2*(j+8)+2) ≤ 7+c := Nat.clog_le_of_le_pow hbig
  have hnat : physicalRadiusFingerCharge j ≤ 416+46*c := by
    unfold physicalRadiusFingerCharge; omega
  have hreal : (physicalRadiusFingerCharge j : ℝ) ≤ 416+46*(c : ℝ) := by exact_mod_cast hnat
  have ht := clog_clog_L_le_tau k
  have ht2 := tau_ge_two k
  change (c : ℝ) ≤ 10*tau k at ht
  linarith

end SSSP.Auxiliary
