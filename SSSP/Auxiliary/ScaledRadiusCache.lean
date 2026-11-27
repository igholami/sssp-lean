import SSSP.Primitives.ScaledRegisters

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives

noncomputable def encodeRadiusArrays {n : ℕ} (shift : ℕ) (lower upper : Fin n → ℝ) :
    List (Fin n) → Comp ((Fin n → DyadicRegister shift) × (Fin n → DyadicRegister shift))
  | [] => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
      Comp.emitN .arrayWrite (2 * n) ((fun _ => ⟨zero⟩),(fun _ => ⟨zero⟩))
  | v :: vs => Comp.bind (encodeRadiusArrays shift lower upper vs) fun arrays =>
      Comp.bind (Comp.emitN .arrayRead 2 (lower v,upper v)) fun values =>
        Comp.bind (DyadicRegister.encode shift values.1) fun lo =>
          Comp.bind (DyadicRegister.encode shift values.2) fun hi =>
            Comp.emitN .arrayWrite 2
              (Function.update arrays.1 v lo,Function.update arrays.2 v hi)

theorem encodeRadiusArrays_cost {n : ℕ} (shift : ℕ) (lower upper : Fin n → ℝ)
    (vs : List (Fin n)) :
    (encodeRadiusArrays shift lower upper vs).cost = 1 + 2 * n + (10 * shift + 10) * vs.length := by
  induction vs with
  | nil => simp [encodeRadiusArrays,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost]
  | cons v vs ih =>
    simp only [encodeRadiusArrays,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,
      DyadicRegister.encode_cost,ih,List.length_cons]
    ring

theorem encodeRadiusArrays_correct {n : ℕ} (shift : ℕ) (lower upper : Fin n → ℝ)
    (vs : List (Fin n)) (v : Fin n) (hv : v ∈ vs) :
    ((encodeRadiusArrays shift lower upper vs).val.1 v).denote = lower v ∧
      ((encodeRadiusArrays shift lower upper vs).val.2 v).denote = upper v := by
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [encodeRadiusArrays,Comp.bind_val',Comp.emitN_val]
    by_cases he : v = w
    · subst v
      simp only [Function.update_self,DyadicRegister.encode_denote]
      trivial
    · rw [Function.update_of_ne he,Function.update_of_ne he]
      exact ih (List.mem_of_ne_of_mem he hv)

structure ScaledRadiusCache {n : ℕ} (rawLower rawUpper : Fin n → ℝ) where
  lower : Fin n → DyadicRegister 7
  upper : Fin n → DyadicRegister 7
  lower_spec : ∀ v, (lower v).denote = rawLower v
  upper_spec : ∀ v, (upper v).denote = rawUpper v

noncomputable def buildScaledRadiusCache {n : ℕ} (lower upper : Fin n → ℝ) :
    Comp (ScaledRadiusCache lower upper) :=
  let run := encodeRadiusArrays 7 lower upper (List.finRange n)
  { val := {
      lower := run.val.1
      upper := run.val.2
      lower_spec := fun v => (encodeRadiusArrays_correct 7 lower upper _ v (List.mem_finRange v)).1
      upper_spec := fun v => (encodeRadiusArrays_correct 7 lower upper _ v (List.mem_finRange v)).2 }
    trace := run.trace }

theorem buildScaledRadiusCache_cost {n : ℕ} (lower upper : Fin n → ℝ) :
    (buildScaledRadiusCache lower upper).cost ≤ 82 * n + 1 := by
  have h := encodeRadiusArrays_cost 7 lower upper (List.finRange n)
  simp only [List.length_finRange] at h
  change (encodeRadiusArrays 7 lower upper (List.finRange n)).cost ≤ _
  omega

end SSSP.Auxiliary
