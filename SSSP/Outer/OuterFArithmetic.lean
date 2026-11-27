import SSSP.Outer.OuterScales
import SSSP.Primitives.WordMultiply
import SSSP.Primitives.WordClog
import SSSP.Model.ControlPrimitives

/-! Counted integer setup for the outer alignment factor. The real power is a
specification; all operational scale changes use the returned integer exponent. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-! ### The alignment factor as a power of two -/

/-- Binary exponent `c` of the alignment factor `F = 2^c`, fixed once from integer parameters. -/
noncomputable def outerFExp : ℕ :=
  Nat.clog 2 (2 * cert.pCeil * (2 * D.h + 1) * (2048 * D.h) ^ 2 + 1)

theorem outerF_eq_pow : outerF D cert = (2 : ℝ) ^ outerFExp D cert := by
  have hconstant : (8 : ℕ)*16^2=2048 :=by norm_num
  simp only [outerF,outerFNat,outerFExp,hconstant,←cert.pCeil_eq,Nat.cast_pow,Nat.cast_ofNat]

/-- Actual scalar setup, independent of graph-indexed metadata. -/
@[inline] private def outerFProgram (multiply : ℕ→ℕ→Comp ℕ) (logarithm : ℕ→Comp ℕ)
    (parameter block : ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .wordAdd (parameter+0)) fun parameter =>
  Comp.bind (Comp.emit .wordAdd (block+0)) fun block =>
  Comp.bind (Comp.emit .wordAdd (block+1)) fun height =>
  Comp.bind (Comp.emit .wordAdd (height+height)) fun twiceH =>
  Comp.bind (Comp.emit .wordAdd (twiceH+1)) fun oddH =>
  Comp.bind (Comp.emit .wordAdd (parameter+parameter)) fun twiceP =>
  Comp.bind (Comp.invoke (fun _=>multiply twiceP oddH)) fun first =>
  Comp.bind (Comp.invoke (fun _=>multiply 2048 height)) fun width =>
  Comp.bind (Comp.invoke (fun _=>multiply width width)) fun square =>
  Comp.bind (Comp.invoke (fun _=>multiply first square)) fun product =>
  Comp.bind (Comp.emit .wordAdd (product+1)) fun argument =>Comp.invoke (fun _=>logarithm argument)


private def storedOuterFArgument (parameter block : ℕ) : ℕ :=
  2*parameter*(2*(block+1)+1)*(2048*(block+1))^2+1

private theorem outerFArgument_eq (p h : ℕ) :
    (p+p)*(h+h+1)*((2048*h)*(2048*h))+1=
      2*p*(2*h+1)*(2048*h)^2+1 := by
  rw [←two_mul p,←two_mul h,pow_two]

private theorem outerFProgram_val (multiply : ℕ→ℕ→Comp ℕ) (logarithm : ℕ→Comp ℕ)
    (multiply_val : ∀a b,(multiply a b).val=a*b)
    (logarithm_val : ∀n,(logarithm n).val=Nat.clog 2 n) (parameter block : ℕ) :
    (outerFProgram multiply logarithm parameter block).val=Nat.clog 2 (storedOuterFArgument parameter block) :=by
  unfold outerFProgram
  simp only [Comp.bind_val',Comp.emit_val,Comp.invoke_val,multiply_val,logarithm_val,Nat.add_zero]
  simpa only [storedOuterFArgument] using congrArg (Nat.clog 2) (outerFArgument_eq parameter (block+1))

private theorem outerFProgram_cost (multiply : ℕ→ℕ→Comp ℕ) (logarithm : ℕ→Comp ℕ)
    (multiply_val : ∀a b,(multiply a b).val=a*b)
    (logarithm_val : ∀n,(logarithm n).val=Nat.clog 2 n)
    (multiply_cost : ∀a b,(multiply a b).cost≤18*Nat.clog 2 (b+1)+7)
    (logarithm_cost : ∀n,(logarithm n).cost≤8*Nat.clog 2 n+4)
    (parameter block : ℕ) (hp : 1≤parameter) :
    (outerFProgram multiply logarithm parameter block).cost≤100*Nat.clog 2 (storedOuterFArgument parameter block)+60 :=by
  let A := 2*parameter*(2*(block+1)+1)
  let B := 2048*(block+1)
  let n := A*B^2+1
  have hh : 1≤(block+1) := by omega
  have ha : 1≤A :=by
    dsimp only [A]
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hb : 1≤B := by dsimp only [B];omega
  have hb2 : 1≤B^2 :=one_le_pow₀ hb
  have hA : A≤A*B^2 := Nat.le_mul_of_pos_right A (by omega)
  have hB2 : B^2≤A*B^2 := Nat.le_mul_of_pos_left _ (by omega)
  have hB : B≤B^2 :=by simpa only [pow_two] using (Nat.le_mul_self B)
  have hodd : 2*(block+1)+1≤A :=by
    dsimp only [A]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hAn : A+1≤n := by dsimp only [n];omega
  have hB2n : B^2+1≤n := by dsimp only [n];omega
  have hBn : B+1≤n := by omega
  have hhB : (block+1)≤B := by dsimp only [B];omega
  have hc : Nat.clog 2 n=Nat.clog 2 (storedOuterFArgument parameter block) := by
    dsimp only [n,A,B,storedOuterFArgument]
  have product_bound (x y : ℕ) (hy : y+1≤n) :
      (multiply x y).cost≤18*Nat.clog 2 (storedOuterFArgument parameter block)+7 := by
    have hm := multiply_cost x y
    have hl := Nat.clog_mono_right 2 hy
    rw [hc] at hl
    omega
  have h1 := product_bound (parameter+parameter) ((block+1)+(block+1)+1) (by omega)
  have h2 := product_bound 2048 (block+1) (by omega)
  have h3 := product_bound B B (by omega)
  have h4 := product_bound A (B*B) (by simpa only [pow_two] using hB2n)
  have hlog := logarithm_cost n
  rw [hc] at hlog
  unfold outerFProgram
  simp only [Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,Comp.emit_cost,
    Comp.emit_val,multiply_val,Nat.add_zero]
  have heA : (parameter+parameter)*((block+1)+(block+1)+1)=A :=by
    dsimp only [A]
    rw [←two_mul parameter,←two_mul (block+1)]
  rw [heA]
  have heN : A*(B*B)+1=n := by dsimp only [n];rw [pow_two]
  rw [heN]
  dsimp only [A,B] at h1 h2 h3 h4 hlog ⊢
  omega

@[inline] noncomputable def storedOuterFSetup (parameter block : ℕ) : Comp ℕ :=
  outerFProgram wordMultiply wordClog parameter block

@[simp] theorem storedOuterFSetup_val (parameter block : ℕ) :
    (storedOuterFSetup parameter block).val=Nat.clog 2 (storedOuterFArgument parameter block) :=
  outerFProgram_val wordMultiply wordClog wordMultiply_val wordClog_correct parameter block

theorem storedOuterFSetup_cost (parameter block : ℕ) (hp : 1≤parameter) :
    (storedOuterFSetup parameter block).cost≤100*Nat.clog 2 (storedOuterFArgument parameter block)+60 :=
  outerFProgram_cost wordMultiply wordClog wordMultiply_val wordClog_correct wordMultiply_cost wordClog_cost parameter block hp

/-- Feed the actual retained metadata registers to the scalar kernel. -/
noncomputable def buildOuterFExp : Comp ℕ :=storedOuterFSetup cert.pCeil D.blockSizeWord

@[simp] theorem buildOuterFExp_val : (buildOuterFExp D cert).val=outerFExp D cert :=by
  rw [buildOuterFExp,storedOuterFSetup_val,D.blockSizeWord_eq]
  rfl

theorem buildOuterFExp_cost : (buildOuterFExp D cert).cost≤100*outerFExp D cert+60 :=by
  have hp : 1≤cert.pCeil :=by exact_mod_cast cert.P_ge_one
  have h:=storedOuterFSetup_cost cert.pCeil D.blockSizeWord hp
  simpa only [buildOuterFExp,storedOuterFArgument,D.blockSizeWord_eq,outerFExp,OwnerDecomp.h] using h

attribute [local irreducible] buildOuterFExp

@[inline] private def outerScaleProgram (setup : Comp ℕ) (multiply : ℕ→ℕ→Comp ℕ)
    (double : ℕ→ℝ→Comp ℝ) (j : ℕ) (x : ℝ) : Comp ℝ :=
  Comp.bind (Comp.invoke (fun _=>setup)) fun exponent =>
  Comp.bind (Comp.invoke (fun _=>multiply j exponent)) fun count =>
    Comp.invoke (fun _=>double count x)

private theorem outerScaleProgram_val (setup : Comp ℕ) (multiply : ℕ→ℕ→Comp ℕ)
    (double : ℕ→ℝ→Comp ℝ) (multiply_val : ∀a b,(multiply a b).val=a*b)
    (double_val : ∀n x,(double n x).val=(2:ℝ)^n*x) (j : ℕ) (x : ℝ) :
    (outerScaleProgram setup multiply double j x).val=(2:ℝ)^(j*setup.val)*x :=by
  simp only [outerScaleProgram,Comp.bind_val',Comp.invoke_val,multiply_val,double_val]

private theorem outerScaleProgram_cost (setup : Comp ℕ) (multiply : ℕ→ℕ→Comp ℕ)
    (double : ℕ→ℝ→Comp ℝ) (j : ℕ) (x : ℝ) :
    (outerScaleProgram setup multiply double j x).cost=
      3+setup.cost+(multiply j setup.val).cost+(double (multiply j setup.val).val x).cost :=by
  simp only [outerScaleProgram,Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val]
  omega

/-- Multiply a real register by `F^j`, using the returned counted exponent. -/
noncomputable def scaleByOuterF (j : ℕ) (x : ℝ) : Comp ℝ :=
  outerScaleProgram (buildOuterFExp D cert) wordMultiply Comp.doubleReal j x

@[simp] theorem scaleByOuterF_val (j : ℕ) (x : ℝ) :
    (scaleByOuterF D cert j x).val = outerF D cert ^ j * x :=by
  rw [scaleByOuterF,outerScaleProgram_val _ _ _ wordMultiply_val Comp.doubleReal_val,buildOuterFExp_val]
  rw [outerF_eq_pow,←pow_mul,mul_comm j]

theorem scaleByOuterF_cost_le (j : ℕ) (x : ℝ) (hj : 1≤j) :
    (scaleByOuterF D cert j x).cost≤150*(j*outerFExp D cert+1) := by
  have hs := buildOuterFExp_cost D cert
  have hm := wordMultiply_cost j (outerFExp D cert)
  have hl : Nat.clog 2 (outerFExp D cert+1)≤outerFExp D cert := by
    apply Nat.clog_le_of_le_pow
    have h : outerFExp D cert<2^outerFExp D cert := Nat.lt_two_pow_self
    omega
  rw [scaleByOuterF,outerScaleProgram_cost,buildOuterFExp_val,wordMultiply_val,Comp.doubleReal_cost]
  have hc := Nat.mul_le_mul_right (outerFExp D cert) hj
  omega

/-- The callers use powers at least two; that extra factor pays setup while
preserving the established sharper alignment/support budget. -/
theorem scaleByOuterF_cost_le_large (j : ℕ) (x : ℝ) (hj : 2≤j) :
    (scaleByOuterF D cert j x).cost≤99*(j*outerFExp D cert+1) :=by
  have hs:=buildOuterFExp_cost D cert
  have hm:=wordMultiply_cost j (outerFExp D cert)
  have hl : Nat.clog 2 (outerFExp D cert+1)≤outerFExp D cert :=by
    apply Nat.clog_le_of_le_pow
    have h : outerFExp D cert<2^outerFExp D cert :=Nat.lt_two_pow_self
    omega
  have hc:=Nat.mul_le_mul_right (outerFExp D cert) hj
  rw [scaleByOuterF,outerScaleProgram_cost,buildOuterFExp_val,wordMultiply_val,Comp.doubleReal_cost]
  omega


end SSSP.Outer
