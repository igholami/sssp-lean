import SSSP.Primitives.SFMPackedSplitLookup
import SSSP.Primitives.RegisterDyadicSplitLayout

/-! The actual retained block/root lookup preserves the routing columns
when its split succeeds. Quotient expressions below are specification views
of words loaded from the counted routing cache. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
attribute [local irreducible] RegisterDyadicState.splitRegisteredWithin

theorem splitSFMPacked_layout {capacity slots k : ℕ} {live cacheLive : List (ScalarSpan capacity)}
    {before : ScalarArena capacity}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters)
    (table : RetainedBlockRouting slots parameters.width before cacheLive)
    (sizeWord : ℕ) (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (rootGeometry : ∀ q : Fin slots,q.val*parameters.width < slots →
      state.layout.routing.CompleteTree ⟨(roots.view q).val,by rw [nodes_eq];exact (roots.view q).isLt⟩
        (q.val*parameters.width) parameters.height)
    (position : Fin slots) (updated : RegisterDyadicState capacity slots k live)
    (run : (splitSFMPacked state roots parameters table sizeWord size_eq nodes_eq rootGeometry position).val=some updated) :
    updated.layout=state.layout := by
  simp only [splitSFMPacked,Comp.bindCertified_val,Comp.bind_val',Comp.invoke_val,
    RetainedBlockRouting.read_val,SFMHandleColumn.read_val,Comp.wordAdd_val,packedWordMin_val] at run
  exact state.splitRegisteredWithin_layout position _ _ _ _ _ _ updated run

end SSSP.Primitives
