import SSSP.Primitives.SFMAllocationWithSize
import SSSP.Primitives.SFMStateRouting
import SSSP.Primitives.SFMComponentInitialization

/-! Executed initialization: allocate columns, retain their computed handles,
populate routing, construct the actual descriptor, refresh node caches and
install its owner minimum. Layout parameters are previously computed word
registers; powers and products below occur exclusively in erased proofs.
-/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

structure RegisterDyadicInitialization {capacity slots : ℕ} (parameters : SFMLayoutParameters slots)
    (k : ℕ) (before : ScalarArena capacity) (live : List (ScalarSpan capacity)) where
  allocation : RegisterDyadicAllocation slots k parameters.nodes parameters.padded parameters.descriptorCapacity before live
  result : Option (RegisterDyadicState capacity slots k allocation.inventory)

noncomputable def initializeRegisteredDyadic {capacity slots k : ℕ}
    (parameters : SFMLayoutParameters slots) (slotsPositive : 0<slots) (keysPositive : 0<k)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀ span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (keys : RegisterKeyColumns capacity slots k live)
    (space : before.cursor+9*parameters.nodes+9*slots+parameters.descriptorCapacity+57≤capacity) :
    Comp (RegisterDyadicInitialization parameters k before live) := by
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
  let initialized := Comp.invoke fun _=>routed.val.initializeComponent owner high root parameters.fuel tree parameters.fuel_eq
  exact {
    val := ⟨allocated.val,initialized.val⟩
    trace := sizeWord.trace++allocated.trace++routed.trace++initialized.trace }

end SSSP.Primitives
