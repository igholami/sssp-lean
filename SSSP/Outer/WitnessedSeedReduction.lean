import SSSP.Outer.WitnessedDAGMin
import SSSP.Outer.SeedReduction

/-! Reduce actual seed offers while retaining the attaining record identifier. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

abbrev WitnessSeedOffer (n : ℕ) (α : Type) :=Fin n×ℝ×α

def forgetSeedOffer {n : ℕ} {α : Type} (offer : WitnessSeedOffer n α) : Fin n×ℝ :=
  (offer.1,offer.2.1)

noncomputable def witnessSeedStep {n : ℕ} {α : Type}
    (labels : Fin n → WitnessedMinimum α) (offer : WitnessSeedOffer n α) :
    Comp (Fin n → WitnessedMinimum α) :=
  Comp.bind (Comp.emit .arrayRead offer.1) fun target =>
  Comp.bind (Comp.emit .arrayRead offer.2.1) fun weight =>
  Comp.bind (Comp.emit .arrayRead offer.2.2) fun recordID =>
  Comp.bind (Comp.emit .arrayRead (labels target)) fun old =>
  Comp.bind (compWitnessMin old (some (weight,recordID))) fun next =>
    Comp.emit .arrayWrite (Function.update labels target next)

noncomputable def numericSeedStep {n : ℕ} (labels : Fin n → WithTop ℝ)
    (offer : Fin n×ℝ) : Comp (Fin n → WithTop ℝ) :=
  Comp.bind (Comp.emit .arrayRead (labels offer.1)) fun old =>
  Comp.bind (KeyEntry.compWithTopMin old (offer.2 : WithTop ℝ)) fun next =>
    Comp.emit .arrayWrite (Function.update labels offer.1 next)

@[simp] theorem witnessSeedStep_value {n : ℕ} {α : Type}
    (labels : Fin n → WitnessedMinimum α) (offer : WitnessSeedOffer n α) :
    witnessTableValue (witnessSeedStep labels offer).val=
      (numericSeedStep (witnessTableValue labels) (forgetSeedOffer offer)).val := by
  simp only [witnessSeedStep,numericSeedStep,forgetSeedOffer,Comp.bind_val',Comp.emit_val,
    witnessTableValue_update,KeyEntry.compWithTopMin_val]
  rw [compWitnessMin_value]
  rfl

theorem witnessSeedStep_cost {n : ℕ} {α : Type}
    (labels : Fin n → WitnessedMinimum α) (offer : WitnessSeedOffer n α) :
    (witnessSeedStep labels offer).cost ≤ 12 := by
  have h:=compWitnessMin_cost (labels offer.1) (some (offer.2.1,offer.2.2))
  simp only [witnessSeedStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  omega

theorem foldWitnessSeedOffers_value {n : ℕ} {α : Type} (offers : List (WitnessSeedOffer n α))
    (labels : Fin n → WitnessedMinimum α) :
    witnessTableValue (Comp.foldlM witnessSeedStep labels offers).val=
      (Comp.foldlM numericSeedStep (witnessTableValue labels) (offers.map forgetSeedOffer)).val := by
  induction offers generalizing labels with
  | nil =>simp only [Fold.nil_val,List.map_nil]
  | cons offer rest ih =>
    simp only [Fold.cons_val,List.map_cons]
    rw [ih,witnessSeedStep_value]

theorem foldWitnessSeedOffers_cost {n : ℕ} {α : Type} (offers : List (WitnessSeedOffer n α))
    (labels : Fin n → WitnessedMinimum α) :
    (Comp.foldlM witnessSeedStep labels offers).cost ≤ 17*offers.length+1 :=by
  exact Comp.foldlM_cost_le witnessSeedStep 12 (fun labels offer=>witnessSeedStep_cost labels offer) labels offers

noncomputable def reduceWitnessSeedOffers {n : ℕ} {α : Type}
    (offers : List (WitnessSeedOffer n α)) : Comp (Fin n → WitnessedMinimum α) :=
  Comp.bind (Comp.emitN .arrayWrite n (fun _ =>none)) fun initial =>
    Comp.foldlM witnessSeedStep initial offers

@[simp] theorem reduceWitnessSeedOffers_value {n : ℕ} {α : Type}
    (offers : List (WitnessSeedOffer n α)) :
    witnessTableValue (reduceWitnessSeedOffers offers).val=
      (reduceSeedOffers n (offers.map forgetSeedOffer)).val := by
  simp only [reduceWitnessSeedOffers,reduceSeedOffers,Comp.bind_val',Comp.emitN_val,
    foldWitnessSeedOffers_value]
  rfl

theorem reduceWitnessSeedOffers_cost {n : ℕ} {α : Type}
    (offers : List (WitnessSeedOffer n α)) :
    (reduceWitnessSeedOffers offers).cost ≤ n+17*offers.length+1 := by
  have h:=foldWitnessSeedOffers_cost offers (fun _ =>none)
  simp only [reduceWitnessSeedOffers,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  omega

def WitnessOffersOrigin {n : ℕ} {α : Type} (offers : List (WitnessSeedOffer n α))
    (labels : Fin n → WitnessedMinimum α) : Prop :=
  ∀v w id,labels v=some (w,id) →(v,w,id)∈offers

theorem witnessSeedStep_origin {n : ℕ} {α : Type}
    (all : List (WitnessSeedOffer n α)) (offer : WitnessSeedOffer n α)
    (labels : Fin n → WitnessedMinimum α) (ho : offer∈all)
    (hl : WitnessOffersOrigin all labels) :
    WitnessOffersOrigin all (witnessSeedStep labels offer).val := by
  intro v w id h
  simp only [witnessSeedStep,Comp.bind_val',Comp.emit_val] at h
  by_cases he : v=offer.1
  · subst v
    rw [Function.update_self] at h
    rcases compWitnessMin_selects (labels offer.1) (some (offer.2.1,offer.2.2)) with hm|hm
    · exact hl _ w id (hm.symm.trans h)
    · have hv:=Option.some.inj (hm.symm.trans h)
      have hw : offer.2.1=w :=congrArg Prod.fst hv
      have hi : offer.2.2=id :=congrArg Prod.snd hv
      rw [←hw,←hi]
      exact ho
  · rw [Function.update_of_ne he] at h
    exact hl v w id h

theorem foldWitnessSeedOffers_origin {n : ℕ} {α : Type}
    (all offers : List (WitnessSeedOffer n α)) (labels : Fin n → WitnessedMinimum α)
    (ho : ∀e∈offers,e∈all) (hl : WitnessOffersOrigin all labels) :
    WitnessOffersOrigin all (Comp.foldlM witnessSeedStep labels offers).val := by
  induction offers generalizing labels with
  | nil =>simpa only [Fold.nil_val] using hl
  | cons offer rest ih =>
    simp only [Fold.cons_val]
    exact ih _ (fun e he =>ho e (List.mem_cons_of_mem _ he))
      (witnessSeedStep_origin all offer labels (ho offer List.mem_cons_self) hl)

theorem reduceWitnessSeedOffers_origin {n : ℕ} {α : Type}
    (offers : List (WitnessSeedOffer n α)) :
    WitnessOffersOrigin offers (reduceWitnessSeedOffers offers).val := by
  apply foldWitnessSeedOffers_origin offers offers (fun _ =>none) (fun e he =>he)
  intro v w id h
  cases h

end SSSP.Outer
