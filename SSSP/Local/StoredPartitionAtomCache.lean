import SSSP.Local.StoredPartitionAtomProvider

/-! Materialize flags, execute the supplied cutoff reader, and retain each
actual atom computation in a dependent array. The cutoff reader's entire
trace is included; no instruction budget replaces that implementation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
namespace PartitionAtomInput
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ} (input : PartitionAtomInput D k)

noncomputable def readPreparedAtomEntry (cutoff : Fin k → ℝ)
    (certificate : AtomThresholdCertificate input cutoff) (flags : Fin k → Bool)
    (hflags : ∀p,flags p=decide (2≤(input.packing.inverse p).size)) (p : Fin k) :
    Comp ((hp : flags p=true) → input.PreparedPartAtom cutoff p) := by
  let flag := Comp.emit .arrayRead (flags p)
  let branch := Comp.emit .branch flag.val
  let run : Comp ((hp : flags p=true) → input.PreparedPartAtom cutoff p) :=
    if take : branch.val=true then
      have hp : 2≤(input.packing.inverse p).size := of_decide_eq_true ((hflags p).symm.trans take)
      Comp.map (fun atom => fun _ => atom) (input.buildPartAtom cutoff certificate p hp)
    else Comp.pure (fun hp => False.elim (take hp))
  exact ⟨run.val,flag.trace++branch.trace++run.trace⟩

 theorem readPreparedAtomEntry_cost (cutoff : Fin k → ℝ)
    (certificate : AtomThresholdCertificate input cutoff) (flags : Fin k → Bool)
    (hflags : ∀p,flags p=decide (2≤(input.packing.inverse p).size)) (p : Fin k) :
    (input.readPreparedAtomEntry cutoff certificate flags hflags p).cost=
      2+(if hp : flags p=true then
        (input.buildPartAtom cutoff certificate p (of_decide_eq_true ((hflags p).symm.trans hp))).cost else 0) := by
  unfold readPreparedAtomEntry
  simp only [Comp.emit_val]
  split_ifs <;>
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.map,Comp.pure]

 theorem readPreparedAtomEntry_cost_le (cutoff : Fin k → ℝ)
    (certificate : AtomThresholdCertificate input cutoff) (flags : Fin k → Bool)
    (hflags : ∀p,flags p=decide (2≤(input.packing.inverse p).size)) (p : Fin k) :
    ((input.readPreparedAtomEntry cutoff certificate flags hflags p).cost : ℝ)≤
      2+2050*(((input.arcs p).length : ℝ)+(input.packing.inverse p).size*tau (input.packing.inverse p).size) := by
  rw [input.readPreparedAtomEntry_cost,Nat.cast_add]
  split_ifs with hp
  · have h := input.buildPartAtom_cost cutoff certificate p
      (of_decide_eq_true ((hflags p).symm.trans hp))
    norm_num only [Nat.cast_ofNat]
    linarith
  · have ht := tau_pos (input.packing.inverse p).size
    have hwork : (0:ℝ)≤((input.arcs p).length : ℝ)+
        (input.packing.inverse p).size*tau (input.packing.inverse p).size := by positivity
    norm_num only [Nat.cast_zero,Nat.cast_ofNat,add_zero]
    nlinarith

structure MaterializedAtomCache (readCutoff : Fin k → Comp ℝ) where
  flags : Fin k → Bool
  flags_eq : ∀p,flags p=decide (2≤(input.packing.inverse p).size)
  cutoffs : Fin k → ℝ
  cutoffs_eq : ∀p,cutoffs p=(readCutoff p).val
  prepared : (p : Fin k) → flags p=true → input.PreparedPartAtom cutoffs p

noncomputable def buildAtomCache (readCutoff : Fin k → Comp ℝ)
    (certificate : AtomThresholdCertificate input (buildDependentTable readCutoff).val) :
    Comp (input.MaterializedAtomCache readCutoff) :=
  Comp.bindWith (buildDependentTable readCutoff) fun cutoffs hcutoffs =>
  Comp.bindWith input.buildAtomFlags fun flags hflags => by
    have hflagSpec : ∀p,flags p=decide (2≤(input.packing.inverse p).size) := fun p =>
      (congrArg (fun f => f p) hflags).trans (input.buildAtomFlags_val p)
    have cert : AtomThresholdCertificate input cutoffs :=
      Eq.mpr (congrArg (AtomThresholdCertificate input) hcutoffs) certificate
    let prepared := buildDependentTable (input.readPreparedAtomEntry cutoffs cert flags hflagSpec)
    exact {
      val := {
        flags := flags
        flags_eq := hflagSpec
        cutoffs := cutoffs
        cutoffs_eq := fun p => (congrArg (fun f => f p) hcutoffs).trans (buildDependentTable_val readCutoff p)
        prepared := prepared.val }
      trace := prepared.trace }

 theorem buildAtomCache_cost_le (readCutoff : Fin k → Comp ℝ)
    (certificate : AtomThresholdCertificate input (buildDependentTable readCutoff).val) :
    ((input.buildAtomCache readCutoff certificate).cost : ℝ)≤
      ((buildDependentTable readCutoff).cost : ℝ)+9*k+
        2050*∑p : Fin k,(((input.arcs p).length : ℝ)+
          (input.packing.inverse p).size*tau (input.packing.inverse p).size) := by
  let cutoff := (buildDependentTable readCutoff).val
  let flags := input.buildAtomFlags.val
  let entry := input.readPreparedAtomEntry cutoff certificate flags input.buildAtomFlags_val
  let cache := buildDependentTable entry
  have hcNat : cache.cost=2*k+∑p : Fin k,(entry p).cost := by
    rw [buildDependentTable_cost,←List.ofFn_eq_map,List.sum_ofFn]
  have hc : (cache.cost : ℝ)=2*k+∑p : Fin k,((entry p).cost : ℝ) := by exact_mod_cast hcNat
  have hs : (∑p : Fin k,((entry p).cost : ℝ))≤
      ∑p : Fin k,(2+2050*(((input.arcs p).length : ℝ)+
        (input.packing.inverse p).size*tau (input.packing.inverse p).size)) := by
    apply Finset.sum_le_sum
    intro p _
    exact input.readPreparedAtomEntry_cost_le cutoff certificate flags input.buildAtomFlags_val p
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold buildAtomCache
  rw [Comp.bindWith_cost,Comp.bindWith_cost]
  simp only [Nat.cast_add]
  change ((buildDependentTable readCutoff).cost : ℝ)+((input.buildAtomFlags.cost : ℝ)+(cache.cost : ℝ))≤_
  rw [input.buildAtomFlags_cost,hc]
  norm_num only [Nat.cast_mul,Nat.cast_ofNat]
  linarith

end PartitionAtomInput
end SSSP.Local
