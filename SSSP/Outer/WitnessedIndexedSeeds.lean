import SSSP.Outer.WitnessedSeedReduction
import SSSP.Outer.IndexedSeedConstruction

/-! Copy and regroup existing witnessed minima without discarding their origin. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def witnessIndexedOffers {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) : List (Fin n) →List (WitnessSeedOffer k α)
  | [] =>[]
  | v::rest =>(match values v with | none =>[] | some (w,id) =>[(block v,w,id)])++
      witnessIndexedOffers block values rest

noncomputable def buildWitnessIndexedOffers {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) : List (Fin n) →Comp (List (WitnessSeedOffer k α))
  | [] =>Comp.pure []
  | v::rest =>
    Comp.bind (Comp.emit .arrayRead (values v)) fun value =>
    Comp.bind (Comp.emit .branch value) fun entry =>
      match entry with
      | none =>buildWitnessIndexedOffers block values rest
      | some record =>
        Comp.bind (Comp.emit .arrayRead (block v)) fun target =>
        Comp.bind (Comp.emit .arrayRead record.1) fun weight =>
        Comp.bind (Comp.emit .arrayRead record.2) fun id =>
        Comp.bind (Comp.emitN .arrayWrite 3 (target,weight,id)) fun stored =>
        Comp.bind (buildWitnessIndexedOffers block values rest) fun tail =>
          Comp.emit .arrayWrite (stored::tail)

@[simp] theorem buildWitnessIndexedOffers_val {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) (states : List (Fin n)) :
    (buildWitnessIndexedOffers block values states).val=witnessIndexedOffers block values states := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    simp only [buildWitnessIndexedOffers,witnessIndexedOffers,Comp.bind_val',Comp.emit_val]
    cases values v <;> simp [Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih]

theorem buildWitnessIndexedOffers_cost {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) (states : List (Fin n)) :
    (buildWitnessIndexedOffers block values states).cost ≤ 9*states.length := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    simp only [buildWitnessIndexedOffers,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases values v <;> simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
      Comp.emitN_val,List.length_cons] <;> omega

theorem witnessIndexedOffers_length {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) (states : List (Fin n)) :
    (witnessIndexedOffers block values states).length ≤ states.length := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    simp only [witnessIndexedOffers,List.length_append]
    cases values v <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem witnessIndexedOffers_mem {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) (states : List (Fin n)) (B : Fin k) (w : ℝ) (id : α) :
    (B,w,id)∈witnessIndexedOffers block values states ↔
      ∃v∈states,block v=B ∧values v=some (w,id) := by
  induction states with
  | nil =>simp [witnessIndexedOffers]
  | cons v rest ih =>
    simp only [witnessIndexedOffers,List.mem_append,ih,List.mem_cons]
    cases hv : values v with
    | none =>simp only [List.not_mem_nil,false_or];aesop
    | some record =>
      rcases record with ⟨weight,origin⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      aesop

noncomputable def buildWitnessIndexedSeeds {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) : Comp (Fin k →WitnessedMinimum α) :=
  Comp.bind (buildWitnessIndexedOffers block values (List.finRange n)) reduceWitnessSeedOffers

theorem buildWitnessIndexedSeeds_cost {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) :
    (buildWitnessIndexedSeeds block values).cost ≤ k+26*n+1 := by
  have ho:=buildWitnessIndexedOffers_cost block values (List.finRange n)
  have hr:=reduceWitnessSeedOffers_cost (buildWitnessIndexedOffers block values (List.finRange n)).val
  have hl:=witnessIndexedOffers_length block values (List.finRange n)
  simp only [List.length_finRange] at ho hl
  rw [buildWitnessIndexedOffers_val] at hr
  simp only [buildWitnessIndexedSeeds,Comp.bind_cost',buildWitnessIndexedOffers_val]
  omega

theorem buildWitnessIndexedSeeds_origin {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) (B : Fin k) (w : ℝ) (id : α)
    (h : (buildWitnessIndexedSeeds block values).val B=some (w,id)) :
    ∃v,block v=B ∧values v=some (w,id) := by
  have hm:=reduceWitnessSeedOffers_origin
    (buildWitnessIndexedOffers block values (List.finRange n)).val B w id h
  rw [buildWitnessIndexedOffers_val,witnessIndexedOffers_mem] at hm
  obtain ⟨v,hv,hb,hval⟩:=hm
  exact ⟨v,hb,hval⟩

theorem buildWitnessIndexedSeeds_value {n k : ℕ} {α : Type} (block : Fin n →Fin k)
    (values : Fin n →WitnessedMinimum α) :
    witnessTableValue (buildWitnessIndexedSeeds block values).val=
      (buildIndexedSeeds block (witnessTableValue values)).val := by
  let offers:=(witnessIndexedOffers block values (List.finRange n)).map forgetSeedOffer
  have hs:=reduceSeedOffers_spec k offers
  have hr : witnessTableValue (buildWitnessIndexedSeeds block values).val=(reduceSeedOffers k offers).val :=by
    simp only [buildWitnessIndexedSeeds,Comp.bind_val',reduceWitnessSeedOffers_value,buildWitnessIndexedOffers_val]
    rfl
  rw [hr]
  funext B
  have hbound : ∀lo : WithTop ℝ,lo≤(reduceSeedOffers k offers).val B ↔
      ∀v,block v=B →lo≤WitnessedMinimum.value (values v) := by
    intro lo
    constructor
    · intro h v hb
      cases hv : values v with
      | none =>exact le_top
      | some record =>
        rcases record with ⟨w,id⟩
        have hm : (B,w)∈offers :=List.mem_map.mpr ⟨(B,w,id),
          (witnessIndexedOffers_mem block values _ B w id).mpr ⟨v,List.mem_finRange v,hb,hv⟩,rfl⟩
        exact h.trans (hs.1 B w hm)
    · intro h
      apply hs.2.1 B lo
      intro w hw
      obtain ⟨offer,ho,he⟩:=List.mem_map.mp hw
      have hB : offer.1=B :=congrArg Prod.fst he
      have hW : offer.2.1=w :=congrArg Prod.snd he
      obtain ⟨v,hv,hb,hval⟩:=(witnessIndexedOffers_mem block values _ offer.1 offer.2.1 offer.2.2).mp ho
      have hh:=h v (hb.trans hB)
      simpa only [hval,WitnessedMinimum.value,hW] using hh
  apply le_antisymm
  · exact (buildIndexedSeeds_correct block (witnessTableValue values) B _).mpr
      ((hbound _).mp (le_refl _))
  · exact (hbound _).mpr ((buildIndexedSeeds_correct block (witnessTableValue values) B _).mp (le_refl _))

end SSSP.Outer
