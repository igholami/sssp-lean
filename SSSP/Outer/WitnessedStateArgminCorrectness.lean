import SSSP.Outer.WitnessedStateArgmin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem buildStateArgminTable_spec {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) (B : Fin k) (lo : WithTop ℝ) :
    lo≤WitnessedMinimum.value ((buildStateArgminTable block threshold).val B) ↔
      ∀v,block v=B →lo≤threshold v := by
  let offers:=(stateThresholdOffers block threshold (List.finRange n)).map forgetSeedOffer
  have hs:=reduceSeedOffers_spec k offers
  have hr : witnessTableValue (buildStateArgminTable block threshold).val=(reduceSeedOffers k offers).val :=by
    simp only [buildStateArgminTable,Comp.bind_val',reduceWitnessSeedOffers_value,buildStateThresholdOffers_val]
    rfl
  change lo≤witnessTableValue (buildStateArgminTable block threshold).val B ↔_
  rw [hr]
  constructor
  · intro h v hb
    cases hv : threshold v with
    | top =>exact le_top
    | coe value =>
      have hm : (B,value)∈offers :=List.mem_map.mpr ⟨(B,value,v),
        (stateThresholdOffers_mem block threshold _ B value v).mpr ⟨List.mem_finRange v,hb,hv⟩,rfl⟩
      exact h.trans (hs.1 B value hm)
  · intro h
    apply hs.2.1 B lo
    intro w hw
    obtain ⟨offer,ho,he⟩:=List.mem_map.mp hw
    have hB : offer.1=B :=congrArg Prod.fst he
    have hW : offer.2.1=w :=congrArg Prod.snd he
    obtain ⟨hv,hb,hval⟩:=(stateThresholdOffers_mem block threshold _ offer.1 offer.2.1 offer.2.2).mp ho
    have hh:=h offer.2.2 (hb.trans hB)
    simpa only [hval,hW] using hh

theorem buildStateArgminTable_minimizer {n k : ℕ} (block : Fin n →Fin k)
    (threshold : Fin n →WithTop ℝ) (B : Fin k) (w : ℝ) (id : Fin n)
    (h : (buildStateArgminTable block threshold).val B=some (w,id)) :
    block id=B ∧threshold id=(w : WithTop ℝ) ∧∀v,block v=B →threshold id≤threshold v := by
  have ho:=buildStateArgminTable_origin block threshold B w id h
  refine ⟨ho.1,ho.2,?_⟩
  have hs:=(buildStateArgminTable_spec block threshold B (w : WithTop ℝ)).mp
    (by rw [h];exact le_refl _)
  simpa only [ho.2] using hs

end SSSP.Outer
