import SSSP.Primitives.SFMPackedComponentPrefix

/-! The two actual operations of one packed initialization step preserve all
previous component certificates and establish the newly initialized interval. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Primitives
open SSSP.Model
namespace PackedComponentPrefix

theorem populate {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (parameters : SFMPackedComponentParameters)
    (count : ℕ) (invariant : PackedComponentPrefix state parameters count)
    (root : Fin state.layout.nodes) (root_eq : root.val=count*parameters.nodeCount)
    (base : ℕ) (positive : 0<parameters.width)
    (interval : base+parameters.width≤ state.layout.padded)
    (room : root.val+(2*parameters.width-1)≤ state.layout.nodes) :
    PackedComponentPrefix (state.populateRouting root base parameters.width positive
      ⟨parameters.height,parameters.width_eq⟩ interval room).val parameters count := by
  constructor
  intro q earlier
  obtain ⟨id,high,idEq,highEq,correct,bounds⟩:=invariant.components q earlier
  have nodeEarlier : ∀ i : Fin slots,id.val≤ i.val→ i.val<high.val→ (state.nodeOf.view i).val<root.val := by
    intro i lower upper
    have bounded:=bounds i lower upper
    have last : (q+1)*parameters.nodeCount≤count*parameters.nodeCount :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨id,high,idEq,highEq,
    state.populateRouting_preserves_component_before root base parameters.width positive
      ⟨parameters.height,parameters.width_eq⟩ interval room id high correct nodeEarlier,bounds⟩

theorem after_initialize {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (parameters : SFMPackedComponentParameters)
    (count : ℕ) (invariant : PackedComponentPrefix state parameters count)
    (id : Fin slots) (high : Fin (slots+1)) (root : Fin state.layout.nodes)
    (idEq : id.val=count*parameters.width)
    (highEq : high.val=min (id.val+parameters.width) slots)
    (rootEq : root.val=count*parameters.nodeCount)
    (tree : state.layout.routing.CompleteTree root id.val parameters.height)
    (space : state.arena.contents.table.written+(2*parameters.height+1)≤ state.arenaCapacity)
    (updated : RegisterDyadicState capacity slots k live)
    (run : (state.initializeComponent id high root parameters.fuel tree parameters.fuel_eq).val=some updated) :
    PackedComponentPrefix updated parameters (count+1) := by
  have positive:=parameters.positive.1
  have nonempty : id.val<high.val := by rw [highEq];have bounded:=id.isLt;omega
  have ends : high.val≤ id.val+2^parameters.height := by
    rw [highEq,←parameters.width_eq]
    exact Nat.min_le_left _ _
  have current:=state.initializeComponent_correct id high root parameters.fuel tree parameters.fuel_eq
    space nonempty le_rfl ends updated run
  constructor
  intro q limit
  by_cases earlier : q<count
  · obtain ⟨old,oldHigh,oldEq,oldHighEq,oldCorrect,oldBounds⟩:=invariant.components q earlier
    have last : q*parameters.width+parameters.width≤count*parameters.width := by
      calc q*parameters.width+parameters.width=(q+1)*parameters.width := by ring
           _≤count*parameters.width := Nat.mul_le_mul_right _ (by omega)
    have oldEnd : oldHigh.val≤ id.val := by
      have clipped:=Nat.min_le_left (q*parameters.width+parameters.width) slots
      rw [oldHighEq,idEq]
      omega
    have maintained:=state.rebuildComponent_preserves_before id old high oldHigh root parameters.fuel tree parameters.fuel_eq
      le_rfl ends space oldCorrect oldEnd updated run
    refine ⟨old,oldHigh,oldEq,oldHighEq,maintained,?_⟩
    intro i lower upper
    have pointer:=state.rebuildComponent_member_before id high root parameters.fuel tree parameters.fuel_eq
      id.val high.val space i (by omega) updated run
    rw [pointer]
    exact oldBounds i lower upper
  · have same : q=count := by omega
    subst q
    refine ⟨id,high,idEq,?_,current,?_⟩
    · rw [←idEq]
      exact highEq
    · intro i lower upper
      have bound:=state.initializeComponent_member_node_bounds id high root parameters.fuel tree parameters.fuel_eq
        space nonempty le_rfl ends i lower upper updated run
      have length : 2*2^parameters.height-1=parameters.nodeCount := by rw [parameters.nodeCount_eq,parameters.width_eq]
      rw [length,rootEq] at bound
      constructor
      · exact bound.1
      · convert bound.2 using 1 <;> ring

end PackedComponentPrefix
end SSSP.Primitives
