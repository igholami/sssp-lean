import SSSP.Primitives.RegisterDyadicInitialization
import SSSP.Primitives.SFMComponentInitializationSuccess

/-! The physical dyadic factory has no reachable construction-failure result
on its positive-size input. Its descriptor reserve is derived from the counted
layout-parameter cache, rather than supplied as a numerical cost premise. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] initializeRegisteredDyadic allocateRegisterDyadicStateWithSize allocateRegisterDyadicState

theorem initializeRegisteredDyadic_succeeds {capacity slots k : ℕ}
    (parameters : SFMLayoutParameters slots) (slotsPositive : 0<slots) (keysPositive : 0<k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live)
    (space : before.cursor+9*parameters.nodes+9*slots+parameters.descriptorCapacity+57≤capacity) :
    let output := (initializeRegisteredDyadic parameters slotsPositive keysPositive before live bounded disjoint keys space).val
    output.result≠none := by
  have padding := parameters.padded_linear slotsPositive
  have paddedPositive : 0<parameters.padded := lt_of_lt_of_le slotsPositive padding.1
  have nodesPositive : 0<parameters.nodes := by rw [parameters.nodes_eq];omega
  have nodesLinear := parameters.node_count_linear slotsPositive
  let sizeWord := Comp.wordAdd keys.finite.span.length 0
  have size_eq : sizeWord.val=slots := by rw [Comp.wordAdd_val,Nat.add_zero,keys.finite.span_length_eq]
  let allocated := Comp.invoke fun _=>allocateRegisterDyadicStateWithSize sizeWord.val size_eq k parameters.nodes parameters.padded
    parameters.descriptorCapacity slotsPositive keysPositive nodesPositive before live bounded disjoint space
  let raw := allocated.val.rawState keys paddedPositive padding.1 padding.2 nodesPositive nodesLinear
  let root : Fin raw.layout.nodes := ⟨0,by change 0<parameters.nodes;exact nodesPositive⟩
  have interval : 0+parameters.padded≤raw.layout.padded := by change 0+parameters.padded≤parameters.padded;omega
  have room : root.val+(2*parameters.padded-1)≤raw.layout.nodes := by
    change 0+(2*parameters.padded-1)≤parameters.nodes
    rw [parameters.nodes_eq]
    omega
  let routed := raw.populateRouting root 0 parameters.padded paddedPositive ⟨parameters.height,parameters.padded_eq⟩ interval room
  have tree : routed.val.layout.routing.CompleteTree root 0 parameters.height :=
    raw.populateRouting_complete_of_eq root 0 parameters.padded parameters.height paddedPositive parameters.padded_eq interval room
  let owner : Fin slots := ⟨0,slotsPositive⟩
  let high : Fin (slots+1) := ⟨sizeWord.val,by rw [size_eq];omega⟩
  have empty : routed.val.arena.contents.table.written=0 := allocated.val.contents.empty
  have descriptorSpace : routed.val.arena.contents.table.written+(2*parameters.height+1)≤routed.val.arenaCapacity := by
    rw [empty]
    change 0+(2*parameters.height+1)≤parameters.descriptorCapacity
    rw [parameters.descriptorCapacity_eq]
    nlinarith
  have start : 0≤owner.val := Nat.zero_le _
  have endBound : high.val≤0+2^parameters.height := by
    change sizeWord.val≤0+2^parameters.height
    rw [size_eq,←parameters.padded_eq]
    omega
  obtain ⟨finished,run⟩ := routed.val.initializeComponent_success owner high root parameters.fuel tree parameters.fuel_eq
    descriptorSpace (by change 0<sizeWord.val;rw [size_eq];exact slotsPositive) start endBound
  unfold initializeRegisteredDyadic
  change (Comp.invoke fun _=>routed.val.initializeComponent owner high root parameters.fuel tree parameters.fuel_eq).val≠none
  change (routed.val.initializeComponent owner high root parameters.fuel tree parameters.fuel_eq).val≠none
  intro failure
  exact Option.some_ne_none _ (run.symm.trans failure)

end SSSP.Primitives
