import SSSP.Primitives.RegisterDyadicInitializationCorrectness

/-! The physical factory returns the frame actually initialized by execution.
The impossible construction-failure case is excluded by its checked safety
proof, while the runtime Option dispatch remains explicitly charged. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure InitializedRegisterDyadic {capacity slots : ℕ} (parameters : SFMLayoutParameters slots)
    (k : ℕ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  allocation : RegisterDyadicAllocation slots k parameters.nodes parameters.padded parameters.descriptorCapacity before live
  state : RegisterDyadicState capacity slots k allocation.inventory

noncomputable def buildInitializedRegisterDyadic {capacity slots k : ℕ}
    (parameters : SFMLayoutParameters slots) (slotsPositive : 0<slots) (keysPositive : 0<k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live)
    (space : before.cursor+9*parameters.nodes+9*slots+parameters.descriptorCapacity+57≤capacity) :
    Comp (InitializedRegisterDyadic parameters k before live) :=
  (Comp.invoke fun _=>initializeRegisteredDyadic parameters slotsPositive keysPositive before live bounded disjoint keys space).bindCertified fun output houtput =>
  (Comp.branchValue output.result).bindCertified fun selected hselected =>
    match selected with
    | none => by
      have safe : output.result≠none := by
        rw [houtput,Comp.invoke_val]
        exact initializeRegisteredDyadic_succeeds parameters slotsPositive keysPositive before live bounded disjoint keys space
      exact False.elim (safe (by simpa only [Comp.branchValue_val] using hselected.symm))
    | some state => Comp.pure ⟨output.allocation,state⟩

theorem buildInitializedRegisterDyadic_cost {capacity slots k : ℕ}
    (parameters : SFMLayoutParameters slots) (slotsPositive : 0<slots) (keysPositive : 0<k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live)
    (space : before.cursor+9*parameters.nodes+9*slots+parameters.descriptorCapacity+57≤capacity) :
    (buildInitializedRegisterDyadic parameters slotsPositive keysPositive before live bounded disjoint keys space).cost=
      (initializeRegisteredDyadic parameters slotsPositive keysPositive before live bounded disjoint keys space).cost+2 := by
  unfold buildInitializedRegisterDyadic
  simp only [Comp.bindCertified_cost,Comp.invoke_cost,Comp.branchValue_cost]
  split
  · have empty : (Comp.branchValue (Comp.invoke fun _=>initializeRegisteredDyadic parameters slotsPositive keysPositive
        before live bounded disjoint keys space).val.result).val=none := by assumption
    have safe := initializeRegisteredDyadic_succeeds parameters slotsPositive keysPositive before live bounded disjoint keys space
    exact False.elim (safe (by simpa only [Comp.branchValue_val,Comp.invoke_val] using empty))
  · simp only [Comp.pure_cost]
    omega

end SSSP.Primitives
