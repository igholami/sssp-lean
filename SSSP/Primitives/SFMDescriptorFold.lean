import SSSP.Primitives.RegisterDyadicOperations
import SSSP.Primitives.SFMNodePrefixOperations

/-! Traverse the actual retained node-ID prefix to install descriptor owners
and fold cached scalar minima. The accumulator is a fixed register bundle;
there is no runtime list, node choice, or computed function table.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] def withNodeOwners {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (owners : SFMHandleColumn capacity state.layout.nodes slots live)
    (span : owners.table.span=state.nodeOwner.table.span) :
    RegisterDyadicState capacity slots k live := {
  state with nodeOwner := owners
             memory_disjoint := by simpa only [span] using state.memory_disjoint }

@[inline] noncomputable def foldCachedMinimum {k : ℕ} (best : Option (RegisterKeyEntry k))
    (candidate : RegisterKeyEntry k) : Comp (RegisterKeyEntry k) :=
  Comp.bind (Comp.branchValue best) fun selected=>
    match selected with
    | none => Comp.pure candidate
    | some previous => Comp.invoke fun _=>RegisterKeyEntry.compMin previous candidate

theorem foldCachedMinimum_cost {k : ℕ} (best : Option (RegisterKeyEntry k))
    (candidate : RegisterKeyEntry k) : (foldCachedMinimum best candidate).cost≤25 := by
  cases best with
  | none => simp [foldCachedMinimum,Comp.bind_cost']
  | some previous =>
    have h:=RegisterKeyEntry.compMin_cost previous candidate
    simp only [foldCachedMinimum,Comp.bind_cost',Comp.branchValue_cost,Comp.branchValue_val,Comp.invoke_cost]
    omega

noncomputable def foldDescriptorNodes {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (cursor remaining : ℕ) (best : Option (RegisterKeyEntry k))
    (bounded : cursor+remaining≤state.arena.contents.table.written) :
    Comp (RegisterDyadicState capacity slots k live × Option (RegisterKeyEntry k)) :=
  (Comp.wordZeroGuard remaining).bindCertified fun guard hguard =>
    if stop : guard.val=true then Comp.pure (state,best) else
      have positive : 0<remaining := by
        have hn : remaining≠0 := by
          intro hz
          exact stop (by rw [hguard];simp only [Comp.wordZeroGuard_val,hz,decide_true])
        omega
      have readable : cursor<state.arena.contents.table.written := by omega
      let i : Fin state.arenaCapacity := ⟨cursor,lt_of_lt_of_le readable state.arena.contents.table.written_le⟩
      Comp.bind (Comp.invoke fun _=>state.arena.contents.read i readable) fun node =>
      Comp.bind (Comp.invoke fun _=>state.nodeMinimum.read node) fun candidate =>
      (Comp.invoke fun _=>state.nodeOwner.write node id).bindCertified fun owners howners =>
        have span : owners.table.span=state.nodeOwner.table.span := by
          rw [howners,Comp.invoke_val,SFMHandleColumn.write_span]
        let updated := state.withNodeOwners owners span
        Comp.bind (foldCachedMinimum best candidate) fun nextBest =>
        (Comp.wordAdd cursor 1).bindCertified fun next hnext =>
        (Comp.wordSub remaining 1).bindCertified fun left hleft =>
          Comp.invoke fun _=>foldDescriptorNodes updated id next left (some nextBest)
            (by rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val];change cursor+1+(remaining-1)≤state.arena.contents.table.written;omega)
termination_by remaining
decreasing_by rw [hleft,Comp.wordSub_val];omega

private theorem bindCostUpper {α β : Type} (run : Comp α) (next : α→Comp β)
    (a b : ℕ) (first : run.cost≤a) (rest : ∀ value,(next value).cost≤b) :
    (Comp.bind run next).cost≤a+b := by
  rw [Comp.bind_cost']
  exact Nat.add_le_add first (rest run.val)

private theorem certifiedCostUpper {α β : Type} (run : Comp α)
    (next : (value : α)→value=run.val→Comp β) (a b : ℕ) (first : run.cost≤a)
    (rest : ∀ value equality,(next value equality).cost≤b) :
    (Comp.bindCertified run next).cost≤a+b := by
  rw [Comp.bindCertified_cost]
  exact Nat.add_le_add first (rest run.val rfl)

theorem foldDescriptorNodes_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (cursor remaining : ℕ) (best : Option (RegisterKeyEntry k))
    (bounded : cursor+remaining≤state.arena.contents.table.written) :
    (state.foldDescriptorNodes id cursor remaining best bounded).cost≤62*remaining+2 := by
  rw [foldDescriptorNodes]
  simp only [Comp.bindCertified_cost,Comp.wordZeroGuard_cost]
  split_ifs with stop
  · have hz : remaining=0 := of_decide_eq_true stop
    simp only [Comp.pure_cost,hz];omega
  · have positive : 0<remaining := by
      have hn : remaining≠0 := by intro hz;exact stop (decide_eq_true hz)
      omega
    calc
      _ ≤ 2+(5+(22+(5+(25+(1+(1+(1+(62*(remaining-1)+2)))))))) := by
        apply Nat.add_le_add_left
        apply bindCostUpper (a:=5)
        · simp only [Comp.invoke_cost,SFMNodePrefixColumn.read_cost];omega
        · intro node
          apply bindCostUpper (a:=22)
          · have h:=RegisterKeyColumns.read_cost state.nodeMinimum node
            simp only [Comp.invoke_cost];omega
          · intro candidate
            apply certifiedCostUpper (a:=5)
            · simp only [Comp.invoke_cost,SFMHandleColumn.write_cost];omega
            · intro owners howners
              apply bindCostUpper (a:=25)
              · exact foldCachedMinimum_cost best candidate
              · intro nextBest
                apply certifiedCostUpper (a:=1)
                · exact (Comp.wordAdd_cost _ _).le
                · intro next hnext
                  apply certifiedCostUpper (a:=1)
                  · exact (Comp.wordSub_cost _ _).le
                  · intro left hleft
                    let updated := state.withNodeOwners owners (by
                      rw [howners,Comp.invoke_val,SFMHandleColumn.write_span])
                    have room : next+left≤updated.arena.contents.table.written := by
                      rw [hnext,hleft,Comp.wordAdd_val,Comp.wordSub_val]
                      change cursor+1+(remaining-1)≤state.arena.contents.table.written
                      omega
                    have recursiveBound := foldDescriptorNodes_cost updated id next left (some nextBest) room
                    have estimate := recursiveBound.trans (show 62*left+2≤62*(remaining-1)+2 by
                      rw [hleft,Comp.wordSub_val])
                    rw [Comp.invoke_cost]
                    exact Nat.add_le_add_left estimate 1
      _ ≤62*remaining+2 := by omega
termination_by remaining
decreasing_by rw [hleft,Comp.wordSub_val];omega

end RegisterDyadicState
end SSSP.Primitives
