import SSSP.Primitives.SFMTreeWord
import SSSP.Primitives.SFMPackedComponentParameters

/-! Prefix invariant for the roots actually stored during packed forward
initialization. Later tree population touches only its fresh preorder range,
so all earlier routing certificates remain true. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives

structure PackedRoutingPrefix {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (count : ℕ) : Prop where
  positions : ∀ q : Fin slots,q.val<count → (roots.view q).val=q.val*parameters.nodeCount
  trees : ∀ q : Fin slots,q.val<count →
    state.layout.CompleteTreeWord (roots.view q).val (q.val*parameters.width) parameters.height

namespace RegisterDyadicState

theorem populateRouting_packed_prefix {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (count cursor base : ℕ)
    (invariant : PackedRoutingPrefix state roots parameters count)
    (cursor_eq : cursor=count*parameters.nodeCount)
    (root : Fin state.layout.nodes) (root_eq : root.val=cursor)
    (positive : 0<parameters.width)
    (interval : base+parameters.width≤state.layout.padded)
    (room : root.val+(2*parameters.width-1)≤state.layout.nodes) :
    PackedRoutingPrefix (state.populateRouting root base parameters.width positive
      ⟨parameters.height,parameters.width_eq⟩ interval room).val roots parameters count := by
  constructor
  · exact invariant.positions
  · intro q earlier rootBound
    change (roots.view q).val<state.layout.nodes at rootBound
    let oldRoot : Fin state.layout.nodes := ⟨(roots.view q).val,rootBound⟩
    have tree:=invariant.trees q earlier rootBound
    have oldEnd : (roots.view q).val+parameters.nodeCount≤cursor := by
      rw [invariant.positions q earlier,cursor_eq]
      calc q.val*parameters.nodeCount+parameters.nodeCount=(q.val+1)*parameters.nodeCount := by ring
           _≤count*parameters.nodeCount := Nat.mul_le_mul_right _ (by omega)
    change (state.layout.routing.populate root base parameters.width positive
      ⟨parameters.height,parameters.width_eq⟩ interval room).val.CompleteTree oldRoot
        (q.val*parameters.width) parameters.height
    apply DyadicRoutingColumns.CompleteTree.congr tree
    intro node lower upper
    have shape : 2*2^parameters.height-1=parameters.nodeCount := by rw [parameters.nodeCount_eq,parameters.width_eq]
    have below : node.val<root.val := by
      change node.val<(roots.view q).val+(2*2^parameters.height-1) at upper
      rw [shape] at upper
      omega
    exact DyadicRoutingColumns.populate_observe_outside state.layout.routing root base parameters.width positive
      ⟨parameters.height,parameters.width_eq⟩ interval room node (Or.inl below)

end RegisterDyadicState
end SSSP.Primitives
