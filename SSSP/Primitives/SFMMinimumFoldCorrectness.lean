import SSSP.Primitives.SFMOwnerFoldCorrectness

/-! Erased minimum-fold semantics for the actual retained descriptor scan.
The reference callback exists only in propositions about the computed result;
execution reads the prefix and cached scalar key columns directly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def minimumWordFoldReference {k : ℕ} (read : ℕ→Option (KeyEntry k)) :
    ℕ→ℕ→Option (KeyEntry k)→Option (KeyEntry k)
  | _,0,best => best
  | cursor,remaining+1,best =>
      match read cursor with
      | none => none
      | some candidate => minimumWordFoldReference read (cursor+1) remaining
          (some (match best with | none=>candidate | some previous=>min previous candidate))

namespace RegisterDyadicState

theorem foldCachedMinimum_denote {k : ℕ} (best : Option (RegisterKeyEntry k))
    (candidate : RegisterKeyEntry k) : (foldCachedMinimum best candidate).val.denote =
      match best with | none=>candidate.denote | some previous=>min previous.denote candidate.denote := by
  cases best <;> simp only [foldCachedMinimum,Comp.bind_val',Comp.branchValue_val,
    Comp.pure_val,Comp.invoke_val,RegisterKeyEntry.compMin_val]

theorem foldDescriptorNodes_minimum {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (cursor remaining : ℕ) (best : Option (RegisterKeyEntry k))
    (bounded : cursor+remaining≤state.arena.contents.table.written) :
    (state.foldDescriptorNodes id cursor remaining best bounded).val.2.map RegisterKeyEntry.denote =
      minimumWordFoldReference (cachedDescriptorEntryReference state) cursor remaining (best.map RegisterKeyEntry.denote) := by
  induction remaining generalizing state cursor best with
  | zero =>
    rw [foldDescriptorNodes]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,decide_true,dite_true,
      Comp.pure_val,minimumWordFoldReference]
  | succ remaining ih =>
    rw [foldDescriptorNodes]
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,Nat.succ_ne_zero,
      decide_false,Bool.false_eq_true,dite_false]
    have readable : cursor<state.arena.contents.table.written := by omega
    let index : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
    let node := (state.arena.contents.read index readable).val
    let owners := (state.nodeOwner.write node id).val
    let updated := state.withNodeOwners owners (SFMHandleColumn.write_span _ _ _)
    let nextBest := (foldCachedMinimum best (state.nodeMinimum.read node).val).val
    have room : cursor+1+remaining≤updated.arena.contents.table.written := by
      change cursor+1+remaining≤state.arena.contents.table.written
      omega
    change (updated.foldDescriptorNodes id (cursor+1) remaining (some nextBest) room).val.2.map RegisterKeyEntry.denote = _
    rw [ih updated (cursor+1) (some nextBest) room]
    have unchanged : cachedDescriptorEntryReference updated=cachedDescriptorEntryReference state := rfl
    rw [unchanged,minimumWordFoldReference]
    have read : cachedDescriptorEntryReference state cursor=some (state.nodeMinimum.read node).val.denote := by
      simp only [cachedDescriptorEntryReference,dif_pos readable,RegisterKeyColumns.read_val]
      rfl
    rw [read]
    apply congrArg (minimumWordFoldReference (cachedDescriptorEntryReference state) (cursor+1) remaining)
    cases best <;> simp only [Option.map_none,Option.map_some,nextBest,foldCachedMinimum_denote]

end RegisterDyadicState
end SSSP.Primitives
