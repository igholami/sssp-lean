import SSSP.Primitives.EulerTourConstruction

/-! Decode a shape mask and construct its stored ancestor rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

def decodeStoredShapeBits : ℕ → ℕ → Comp (List Bool)
  | 0,_ => Comp.pure []
  | fuel+1,code =>
    Comp.bind (Comp.emit .wordCmp (decide (code≤1))) fun small =>
    if small then Comp.pure [] else
    Comp.bind (Comp.emit .wordBit (decide (code%2=1))) fun bit =>
    Comp.bind (Comp.emit .wordShift (code/2)) fun restCode =>
    Comp.bind (decodeStoredShapeBits fuel restCode) fun rest =>
      Comp.emit .arrayWrite (bit::rest)

theorem decodeStoredShapeBits_correct (fuel code : ℕ) (hc : code<2^fuel) :
    (decodeStoredShapeBits fuel code).val=natToBits code := by
  induction fuel generalizing code with
  | zero => have hz : code=0 := by simpa using hc
            subst code
            simp [decodeStoredShapeBits,natToBits]
  | succ fuel ih =>
    rw [natToBits]
    by_cases h : code≤1
    · simp [decodeStoredShapeBits,h,Comp.bind_val',Comp.emit_val]
    · have hp : 2^(fuel+1)=2^fuel*2 := by rw [pow_succ]
      have hd : code/2<2^fuel := by omega
      simp [decodeStoredShapeBits,h,Comp.bind_val',Comp.emit_val,ih _ hd]

theorem decodeStoredShapeBits_length (fuel code : ℕ) :
    (decodeStoredShapeBits fuel code).val.length≤fuel := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    simp only [decodeStoredShapeBits,Comp.bind_val',Comp.emit_val]
    split_ifs <;> simp only [Comp.pure_val,Comp.bind_val',Comp.emit_val,List.length_nil,List.length_cons]
    · omega
    · have hh := ih (code/2);omega

theorem decodeStoredShapeBits_cost (fuel code : ℕ) :
    (decodeStoredShapeBits fuel code).cost≤1+4*fuel := by
  induction fuel generalizing code with
  | zero => simp [decodeStoredShapeBits]
  | succ fuel ih =>
    simp only [decodeStoredShapeBits,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    split_ifs <;> simp only [Comp.pure_cost,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    · omega
    · have hh := ih (code/2);omega

abbrev StoredShapeState := List ℕ × ℕ × Array (Array ℕ)

def storedShapeStateSpec (state : StoredShapeState) : List ℕ × ℕ × List (List ℕ) :=
  (state.1,state.2.1,state.2.2.toList.map Array.toList)

def parseStoredShapeBits : List Bool → StoredShapeState → Comp StoredShapeState
  | [],state => Comp.pure state
  | true::rest,state =>
    Comp.bind (Comp.emit .arrayWrite (state.2.1::state.1)) fun stack =>
    Comp.bind (reverseStoredWordList stack) fun ancestors =>
    Comp.bind (copyWordListToArray ancestors #[]) fun row =>
    Comp.bind (Comp.emit .wordAdd (state.2.1+1)) fun next =>
    Comp.bind (Comp.emitN .arrayWrite 2 (state.2.2.push row)) fun entries =>
      parseStoredShapeBits rest (stack,next,entries)
  | false::rest,state =>
    Comp.bind (Comp.emit .arrayRead state.1.tail) fun stack =>
      parseStoredShapeBits rest (stack,state.2)

theorem parseStoredShapeBits_correct (bits : List Bool) (state : StoredShapeState) :
    storedShapeStateSpec (parseStoredShapeBits bits state).val=
      parseShapeAux bits (storedShapeStateSpec state).1
        (storedShapeStateSpec state).2.1 (storedShapeStateSpec state).2.2 := by
  induction bits generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    cases bit with
    | false => simpa only [parseStoredShapeBits,Comp.bind_val',Comp.emit_val,
        storedShapeStateSpec,parseShapeAux] using ih (state.1.tail,state.2)
    | true =>
      simp only [parseStoredShapeBits,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
      rw [ih]
      simp only [storedShapeStateSpec,Array.toList_push,List.map_append,List.map_singleton,
        copyWordListToArray_val,Array.toList_empty,List.nil_append,reverseStoredWordList_val,
        parseShapeAux]

theorem parseStoredShapeBits_cost (bits : List Bool) (state : StoredShapeState) :
    (parseStoredShapeBits bits state).cost ≤
      (8+4*(state.1.length+bits.length))*bits.length := by
  induction bits generalizing state with
  | nil => simp [parseStoredShapeBits]
  | cons bit rest ih =>
    cases bit with
    | false =>
      have hh := ih (state.1.tail,state.2)
      have hl : state.1.tail.length≤state.1.length := by simp only [List.length_tail];omega
      simp only [parseStoredShapeBits,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
      nlinarith only [hh,hl]
    | true =>
      have hh := ih (state.2.1::state.1,state.2.1+1,
        state.2.2.push (copyWordListToArray
          (reverseStoredWordList (state.2.1::state.1)).val #[]).val)
      simp only [parseStoredShapeBits,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        Comp.emitN_cost,Comp.emitN_val,reverseStoredWordList_cost,reverseStoredWordList_val,
        copyWordListToArray_cost,List.length_reverse,List.length_cons]
      simp only [List.length_cons,reverseStoredWordList_val] at hh
      nlinarith only [hh]

end SSSP.Primitives
