import SSSP.Local.StateGraph
import SSSP.Primitives.PackedVertices

/-! Enumerate valid copies from retained coordinate/shell tables and pack the
returned raw identifiers. Shell values are explicit inputs to this stage. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical

 def copyKindEquiv : CopyKind ≃ Fin 4 where
  toFun := fun k => match k with
    | .inNative => 0 | .inLower => 1 | .outNative => 2 | .outUpper => 3
  invFun := fun i => if i=0 then .inNative else if i=1 then .inLower else if i=2 then .outNative else .outUpper
  left_inv := by intro k; cases k <;> decide
  right_inv := by intro i; fin_cases i <;> decide

 def rawStateEquiv (n : ℕ) : (Fin n × CopyKind) ≃ Fin (n*4) :=
  (Equiv.prodCongr (Equiv.refl _) copyKindEquiv).trans finProdFinEquiv

variable {G : PosGraph} (P : RadialParams G)

noncomputable def testRawStateCopy (coordinate : Fin G.n → ℝ) (shell : Fin G.n → ℕ)
    (raw : Fin (G.n*4)) : Comp Bool :=
  Comp.bind (Comp.emit .wordShift ((rawStateEquiv G.n).symm raw)) fun state =>
  Comp.bind (Comp.emit .branch state.2) fun kind =>
    match kind with
    | .inNative | .outNative => Comp.pure true
    | .outUpper => Comp.bind (Comp.emit .arrayRead (coordinate state.1)) fun c =>
        Comp.emit .realCompare (decide (0 < c))
    | .inLower => Comp.bind (Comp.emit .arrayRead (coordinate state.1)) fun c =>
        Comp.bind (Comp.emit .realCompare (decide (0 < c))) fun positive =>
        Comp.bind (Comp.emit .arrayRead (shell state.1)) fun i =>
        Comp.bind (Comp.emit .wordCmp (decide (1 ≤ i))) fun lower =>
          Comp.emit .wordBit (positive && lower)

 theorem testRawStateCopy_val (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v=P.coord v)
    (shell : Fin G.n → ℕ) (hs : ∀v,shell v=P.nativeShell v) (raw : Fin (G.n*4)) :
    (testRawStateCopy coordinate shell raw).val =
      P.isValidCopy ((rawStateEquiv G.n).symm raw).1 ((rawStateEquiv G.n).symm raw).2 := by
  simp only [testRawStateCopy,Comp.bind_val',Comp.emit_val]
  cases h : ((rawStateEquiv G.n).symm raw).2 <;> simp [h,Comp.bind_val',Comp.emit_val,Comp.pure_val,
    isValidCopy,hc,hs] <;> rfl

 theorem testRawStateCopy_cost (coordinate : Fin G.n → ℝ) (shell : Fin G.n → ℕ) (raw : Fin (G.n*4)) :
    (testRawStateCopy coordinate shell raw).cost ≤ 7 := by
  simp only [testRawStateCopy,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases ((rawStateEquiv G.n).symm raw).2 <;>
    simp [Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]

noncomputable def scanRawStateCopies (coordinate : Fin G.n → ℝ) (shell : Fin G.n → ℕ) :
    List (Fin (G.n*4)) → Comp (List (Fin (G.n*4)))
  | [] => Comp.pure []
  | raw::rest => Comp.bind (testRawStateCopy coordinate shell raw) fun keep =>
      Comp.bind (Comp.emit .branch keep) fun keep =>
      Comp.bind (scanRawStateCopies coordinate shell rest) fun tail =>
        if keep then Comp.emit .arrayWrite (raw::tail) else Comp.pure tail

 theorem scanRawStateCopies_val (coordinate : Fin G.n → ℝ) (shell : Fin G.n → ℕ)
    (raws : List (Fin (G.n*4))) :
    (scanRawStateCopies coordinate shell raws).val = raws.filter (fun raw => (testRawStateCopy coordinate shell raw).val) := by
  induction raws with
  | nil => rfl
  | cons raw rest ih =>
      simp only [scanRawStateCopies,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]
      cases hk : (testRawStateCopy coordinate shell raw).val <;> simp [hk,Comp.emit_val,Comp.pure_val]

 theorem scanRawStateCopies_cost (coordinate : Fin G.n → ℝ) (shell : Fin G.n → ℕ)
    (raws : List (Fin (G.n*4))) :
    (scanRawStateCopies coordinate shell raws).cost ≤ 9*raws.length := by
  induction raws with
  | nil => rfl
  | cons raw rest ih =>
    have hc := testRawStateCopy_cost coordinate shell raw
    simp only [scanRawStateCopies,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases hk : (testRawStateCopy coordinate shell raw).val <;>
      simp [hk,Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

structure StateCopyEnumeration where
  ids : List (Fin (G.n*4))
  nodup : ids.Nodup
  complete : ∀ raw, raw∈ids ↔
    P.isValidCopy ((rawStateEquiv G.n).symm raw).1 ((rawStateEquiv G.n).symm raw).2=true

noncomputable def enumerateStateCopies
    (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v=P.coord v)
    (shell : Fin G.n → ℕ) (hs : ∀v,shell v=P.nativeShell v) : Comp (StateCopyEnumeration P) := by
  let run := scanRawStateCopies coordinate shell (List.finRange (G.n*4))
  have he := scanRawStateCopies_val coordinate shell (List.finRange (G.n*4))
  exact ⟨{
    ids := run.val
    nodup := by rw [he]; exact (List.nodup_finRange _).filter _
    complete := by
      intro raw
      rw [he,List.mem_filter]
      simp only [List.mem_finRange,true_and,testRawStateCopy_val P coordinate hc shell hs]
  },run.trace⟩

theorem enumerateStateCopies_cost
    (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v=P.coord v)
    (shell : Fin G.n → ℕ) (hs : ∀v,shell v=P.nativeShell v) :
    (enumerateStateCopies P coordinate hc shell hs).cost ≤ 36*G.n := by
  have h := scanRawStateCopies_cost coordinate shell (List.finRange (G.n*4))
  simpa only [enumerateStateCopies,Comp.cost,List.length_finRange,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

 def stateRawIdentifierEquiv (copies : StateCopyEnumeration P) :
    StateVertex P ≃ {raw : Fin (G.n*4) //raw∈copies.ids} where
  toFun := fun z => ⟨rawStateEquiv G.n z.val,(copies.complete _).mpr (by
    simpa only [Equiv.symm_apply_apply] using z.property)⟩
  invFun := fun raw => ⟨(rawStateEquiv G.n).symm raw.val,(copies.complete _).mp raw.property⟩
  left_inv := by intro z; apply Subtype.ext; exact (rawStateEquiv G.n).symm_apply_apply z.val
  right_inv := by intro raw; apply Subtype.ext; exact (rawStateEquiv G.n).apply_symm_apply raw.val

end SSSP.Local
