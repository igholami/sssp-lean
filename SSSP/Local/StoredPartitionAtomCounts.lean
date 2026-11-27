import SSSP.Local.StoredPartitionAtomCache

/-! Disjoint returned member and arc-ID rows control the sum of the actual
per-part graph/MST computations, without substituting a cost oracle. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
namespace PartitionAtomInput
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ} (input : PartitionAtomInput D k)

 theorem vertexCount_sum_le : (∑p : Fin k,(input.packing.inverse p).size)≤D.N := by
  let vertices := Sigma fun p : Fin k => Fin (input.packing.inverse p).size
  let unpack : vertices → Fin D.N := fun v => ((input.vertexEquiv v.1).symm v.2).val
  have hinj : Function.Injective unpack := by
    rintro ⟨p,u⟩ ⟨q,v⟩ he
    have hp := ((input.vertexEquiv p).symm u).property
    have hq := ((input.vertexEquiv q).symm v).property
    have he' : ((input.vertexEquiv p).symm u).val=((input.vertexEquiv q).symm v).val := he
    have hpq : p=q := hp.symm.trans ((congrArg input.part he').trans hq)
    subst q
    have huv : u=v := (input.vertexEquiv p).symm.injective (Subtype.ext he')
    subst v
    rfl
  simpa only [vertices,Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_injective unpack hinj

 theorem arcCount_sum_le (nodup : ∀p,(input.arcs p).Nodup) :
    (∑p : Fin k,(input.arcs p).length)≤D.M := by
  let arcs := Sigma fun p : Fin k => Fin (input.arcs p).length
  let unpack : arcs → Fin D.M := fun e => (input.arcs e.1)[e.2.val]
  have hinj : Function.Injective unpack := by
    rintro ⟨p,i⟩ ⟨q,j⟩ he
    have hp := (input.arcs_sound p ((input.arcs p)[i.val]) (List.getElem_mem i.isLt)).1
    have hq := (input.arcs_sound q ((input.arcs q)[j.val]) (List.getElem_mem j.isLt)).1
    have he' : (input.arcs p)[i.val]=(input.arcs q)[j.val] := he
    have hpq : p=q := hp.symm.trans ((congrArg (fun e => input.part (D.src e)) he').trans hq)
    subst q
    have hij : i=j := Fin.ext ((nodup p).getElem_inj_iff.mp he')
    subst j
    rfl
  simpa only [arcs,Fintype.card_sigma,Fintype.card_fin] using Fintype.card_le_of_injective unpack hinj

include input in
 theorem partCount_le : k≤D.N := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective input.part input.part_surj

 theorem buildAtomCache_cost_state (readCutoff : Fin k → Comp ℝ)
    (certificate : AtomThresholdCertificate input (buildDependentTable readCutoff).val)
    (nodup : ∀p,(input.arcs p).Nodup) :
    ((input.buildAtomCache readCutoff certificate).cost : ℝ)≤
      ((buildDependentTable readCutoff).cost : ℝ)+2100*((D.M : ℝ)+(D.N : ℝ)*tau D.N) := by
  have hc := input.buildAtomCache_cost_le readCutoff certificate
  have hn := input.vertexCount_sum_le
  have hm := input.arcCount_sum_le nodup
  have hk := input.partCount_le
  have hpart : ∀p : Fin k,(input.packing.inverse p).size≤D.N := fun p =>
    (Finset.single_le_sum (fun q _ => Nat.zero_le (input.packing.inverse q).size) (Finset.mem_univ p)).trans hn
  have hs : (∑p : Fin k,(((input.arcs p).length : ℝ)+
      (input.packing.inverse p).size*tau (input.packing.inverse p).size))≤
      (D.M : ℝ)+(D.N : ℝ)*tau D.N := by
    calc
      _ ≤ ∑p : Fin k,(((input.arcs p).length : ℝ)+(input.packing.inverse p).size*tau D.N) := by
        apply Finset.sum_le_sum
        intro p _
        have hh := mul_le_mul_of_nonneg_left (tau_mono (hpart p))
          (Nat.cast_nonneg (input.packing.inverse p).size : (0:ℝ)≤_)
        linarith
      _ = (∑p : Fin k,((input.arcs p).length : ℝ))+
          (∑p : Fin k,((input.packing.inverse p).size : ℝ))*tau D.N := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul]
      _ ≤ _ := by
        have hnR : (∑p : Fin k,((input.packing.inverse p).size : ℝ))≤(D.N : ℝ) := by exact_mod_cast hn
        have hmR : (∑p : Fin k,((input.arcs p).length : ℝ))≤(D.M : ℝ) := by exact_mod_cast hm
        have hh := mul_le_mul_of_nonneg_right hnR (tau_pos D.N).le
        linarith
  have hkR : (k : ℝ)≤(D.N : ℝ) := by exact_mod_cast hk
  have hnt := mul_le_mul_of_nonneg_left (tau_ge_two D.N) (Nat.cast_nonneg D.N : (0:ℝ)≤_)
  have hm0 : (0:ℝ)≤D.M := Nat.cast_nonneg _
  have hn0 : (0:ℝ)≤D.N := Nat.cast_nonneg _
  nlinarith

end PartitionAtomInput
end SSSP.Local
