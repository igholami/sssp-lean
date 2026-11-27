import SSSP.Primitives.IntegerRealPowerScaling
import SSSP.Model.Asymptotics

/-! Construct a named support from actual aligned block scales. The lower
endpoint is a compared minimum, and the upper endpoint uses shift/add scaling.
No real quotient, logarithm, negative power, or fabricated scale is produced. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def alignedMinFold {b : ℕ} (scales : Fin b →ℝ) : List (Fin b×Bool) →ℝ →ℝ
  | [],current =>current
  | (id,flag)::rest,current =>alignedMinFold scales rest (if flag then min current (scales id) else current)

noncomputable def buildAlignedMinimum {b : ℕ} (scales : Fin b →ℝ) :
    List (Fin b×Bool) →ℝ →Comp ℝ
  | [],current =>Comp.pure current
  | (id,flag)::rest,current =>
    Comp.bind (Comp.emit .arrayRead flag) fun active =>
    Comp.bind (Comp.emit .branch active) fun take =>
      if take then
        Comp.bind (Comp.emit .arrayRead id) fun block =>
        Comp.bind (Comp.emit .arrayRead (scales block)) fun value =>
        Comp.bind (Comp.realMin current value) (buildAlignedMinimum scales rest)
      else buildAlignedMinimum scales rest current

@[simp] theorem buildAlignedMinimum_val {b : ℕ} (scales : Fin b →ℝ)
    (flags : List (Fin b×Bool)) (current : ℝ) :
    (buildAlignedMinimum scales flags current).val=alignedMinFold scales flags current := by
  induction flags generalizing current with
  | nil =>rfl
  | cons flag rest ih =>
    rcases flag with ⟨id,flag⟩
    cases flag  <;> simp only [buildAlignedMinimum,alignedMinFold,Comp.bind_val',Comp.emit_val,
      Comp.realMin_val,ih,Bool.false_eq_true,if_false,if_true]

theorem buildAlignedMinimum_cost {b : ℕ} (scales : Fin b →ℝ)
    (flags : List (Fin b×Bool)) (current : ℝ) :
    (buildAlignedMinimum scales flags current).cost ≤ 7*flags.length := by
  induction flags generalizing current with
  | nil =>rfl
  | cons flag rest ih =>
    rcases flag with ⟨id,flag⟩
    have ht:=ih (min current (scales id))
    have hf:=ih current
    cases flag  <;> simp only [buildAlignedMinimum,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      Comp.realMin_cost,Comp.realMin_val,Bool.false_eq_true,if_false,if_true,List.length_cons]  <;> omega

theorem alignedMinFold_le_current {b : ℕ} (scales : Fin b →ℝ)
    (flags : List (Fin b×Bool)) (current : ℝ) : alignedMinFold scales flags current ≤ current := by
  induction flags generalizing current with
  | nil =>exact le_refl _
  | cons flag rest ih =>
    rcases flag with ⟨id,flag⟩
    cases flag with
    | false =>exact ih current
    | true =>exact (ih (min current (scales id))).trans (min_le_left _ _)

theorem alignedMinFold_le_selected {b : ℕ} (scales : Fin b →ℝ)
    (flags : List (Fin b×Bool)) (current : ℝ) (id : Fin b) (hm : (id,true)∈flags) :
    alignedMinFold scales flags current ≤ scales id := by
  induction flags generalizing current with
  | nil =>cases hm
  | cons flag rest ih =>
    rcases flag with ⟨other,active⟩
    rcases List.mem_cons.mp hm with he|he
    · cases he
      exact (alignedMinFold_le_current scales rest (min current (scales id))).trans (min_le_right _ _)
    · exact ih (if active then min current (scales other) else current) he

theorem alignedMinFold_scaled {b : ℕ} (scales : Fin b →ℝ)
    (flags : List (Fin b×Bool)) (current key factor : ℝ) (hcur : key ≤ factor*current)
    (hflags : ∀id,(id,true)∈flags →key ≤ factor*scales id) :
    key ≤ factor*alignedMinFold scales flags current := by
  induction flags generalizing current with
  | nil =>exact hcur
  | cons flag rest ih =>
    rcases flag with ⟨id,active⟩
    apply ih
    · cases active with
      | false =>exact hcur
      | true =>
        have hv:=hflags id List.mem_cons_self
        by_cases hc : current ≤ scales id
        · simpa only [if_true,min_eq_left hc] using hcur
        · simpa only [if_true,min_eq_right (le_of_not_ge hc)] using hv
    · intro id hm
      exact hflags id (List.mem_cons_of_mem _ hm)

theorem alignedMinFold_pos {b : ℕ} (scales : Fin b →ℝ)
    (flags : List (Fin b×Bool)) (current : ℝ) (hcur : 0 < current)
    (hflags : ∀id,(id,true)∈flags →0 < scales id) : 0 < alignedMinFold scales flags current := by
  induction flags generalizing current with
  | nil =>exact hcur
  | cons flag rest ih =>
    rcases flag with ⟨id,active⟩
    apply ih
    · cases active with
      | false =>exact hcur
      | true =>exact lt_min hcur (hflags id List.mem_cons_self)
    · intro id hm
      exact hflags id (List.mem_cons_of_mem _ hm)

structure AlignedNamedSupport {b : ℕ} (N : ℕ) (key : ℝ) (scales : Fin b →ℝ)
    (flags : List (Fin b×Bool)) where
  interval : ℝ×ℝ
  positive : 0 < interval.1 ∧interval.1 ≤ interval.2
  width : interval.2 ≤ interval.1*(2 : ℝ)^(26*L N)
  lower_le_key : interval.1 ≤ key
  lower_le_selected : ∀id,(id,true)∈flags →interval.1 ≤ scales id
  lower_scaled : key ≤ (N : ℝ)^10*interval.1
  upper_eq : interval.2=(N : ℝ)^16*key

noncomputable def buildAlignedNamedSupport {b : ℕ} (N : ℕ) (hN : 1 ≤ N)
    (key : ℝ) (hkey : 0 < key) (scales : Fin b →ℝ) (flags : List (Fin b×Bool))
    (haligned : ∀id,(id,true)∈flags →key ≤ (N : ℝ)^10*scales id) :
    Comp (AlignedNamedSupport N key scales flags) := by
  let lower:=buildAlignedMinimum scales flags key
  let upper:=scaleRealByNatPower N 16 key
  let stored:=Comp.emitN .arrayWrite 2 (lower.val,upper.val)
  have hNreal : (1 : ℝ) ≤ (N : ℝ) :=by exact_mod_cast hN
  have hpow : (1 : ℝ) ≤ (N : ℝ)^10 :=one_le_pow₀ hNreal
  have hstart : key ≤ (N : ℝ)^10*key :=by nlinarith
  have hlower : key ≤ (N : ℝ)^10*lower.val :=by
    rw [buildAlignedMinimum_val]
    exact alignedMinFold_scaled scales flags key key ((N : ℝ)^10) hstart haligned
  have hselectedPos : ∀id,(id,true)∈flags →0 < scales id :=by
    intro id hm
    have hh:=haligned id hm
    by_contra hn
    have hv : scales id ≤ 0 :=le_of_not_gt hn
    have hmul:=mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ (N : ℝ)^10 by positivity) hv
    linarith
  have hlpos : 0 < lower.val :=by
    rw [buildAlignedMinimum_val]
    exact alignedMinFold_pos scales flags key hkey hselectedPos
  have hlle : lower.val ≤ key :=by
    rw [buildAlignedMinimum_val]
    exact alignedMinFold_le_current scales flags key
  have hueq : upper.val=(N : ℝ)^16*key :=scaleRealByNatPower_val N 16 key
  have hordered : lower.val ≤ upper.val :=by
    rw [hueq]
    have hh : (1 : ℝ) ≤ (N : ℝ)^16 :=one_le_pow₀ hNreal
    nlinarith
  have hNpow : (N : ℝ)^26 ≤ (2 : ℝ)^(26*L N) :=by
    have hn : N ≤ 2^(L N) :=le_trans (by omega : N ≤ N+2) (Nat.le_pow_clog (by decide) (N+2))
    have hc : (N : ℝ) ≤ (2 : ℝ)^(L N) :=by exact_mod_cast hn
    have hp : (N : ℝ)^26 ≤ ((2 : ℝ)^(L N))^26 :=by gcongr
    simpa only [←pow_mul,Nat.mul_comm] using hp
  have hwidth : upper.val ≤ lower.val*(2 : ℝ)^(26*L N) :=by
    calc upper.val =(N : ℝ)^16*key :=hueq
         _  ≤ (N : ℝ)^16*((N : ℝ)^10*lower.val) :=mul_le_mul_of_nonneg_left hlower (by positivity)
         _ =lower.val*(N : ℝ)^26 :=by ring
         _  ≤ lower.val*(2 : ℝ)^(26*L N) :=mul_le_mul_of_nonneg_left hNpow hlpos.le
  exact {
    val := {
      interval:=stored.val
      positive:=⟨hlpos,hordered⟩
      width:=hwidth
      lower_le_key:=hlle
      lower_le_selected:=by
        intro id hm
        change (buildAlignedMinimum scales flags key).val ≤ scales id
        rw [buildAlignedMinimum_val]
        exact alignedMinFold_le_selected scales flags key id hm
      lower_scaled:=hlower
      upper_eq:=hueq }
    trace:=lower.trace++upper.trace++stored.trace }

theorem buildAlignedNamedSupport_cost {b : ℕ} (N : ℕ) (hN : 1 ≤ N)
    (key : ℝ) (hkey : 0 < key) (scales : Fin b →ℝ) (flags : List (Fin b×Bool))
    (haligned : ∀id,(id,true)∈flags →key ≤ (N : ℝ)^10*scales id) :
    (buildAlignedNamedSupport N hN key hkey scales flags haligned).cost ≤ 
      7*flags.length+160*(Nat.log 2 N+1)+116 := by
  have hl:=buildAlignedMinimum_cost scales flags key
  have hu:=scaleRealByNatPower_cost N 16 key
  unfold buildAlignedNamedSupport
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change (buildAlignedMinimum scales flags key).cost+(scaleRealByNatPower N 16 key).cost+2 ≤ _
  omega

end SSSP.Local
