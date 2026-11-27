import SSSP.Primitives.SFMPackedFillStep

/-! Forward initialization of every routing component in a packed frame.
The loop maintains its actual base, component counter and node cursor; its
well-founded measure and multiplication identities are proof-only. A failed
descriptor reservation stays an explicit failure until the capacity theorem
is supplied. No initialized cells or root pointers are replaced by a reference.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

structure SFMPackedFilled (capacity slots k : ℕ) (live : List (ScalarSpan capacity)) where
  state : RegisterDyadicState capacity slots k live
  roots : SFMHandleColumn capacity slots (4*slots) live
  componentCount : ℕ

noncomputable def fillSFMPackedComponents {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount) :
    Comp (Option (SFMPackedFilled capacity slots k live)) :=
  (Comp.wordLt base sizeWord).bindCertified fun test htest=>
  (Comp.branchValue test).bindCertified fun selected hselected=>
    if active : selected=true then
      have activeWord : base<sizeWord := by
        have ht : decide (base<sizeWord)=selected := by
          simpa only [Comp.wordLt_val,Comp.branchValue_val] using (hselected.trans htest).symm
        exact of_decide_eq_true (ht.trans active)
      (Comp.invoke fun _=>fillSFMPackedStep state roots parameters sizeWord base count cursor size_eq
        nodes_eq padded_eq widthBound base_eq cursor_eq activeWord).bindCertified fun output houtput=>
      Comp.bind (Comp.branchValue output) fun selected=>
        match selected with
        | none=>Comp.pure none
        | some updated=>
          have nextBase : updated.nextBase=updated.nextCount*parameters.width := by
            rw [updated.base_eq,updated.count_eq]
            exact (packedTree_advance parameters.width count base cursor base_eq
              (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq)).1
          have nextCursor : updated.nextCursor=updated.nextCount*parameters.nodeCount := by
            rw [updated.cursor_eq,updated.count_eq]
            rw [parameters.nodeCount_eq]
            exact (packedTree_advance parameters.width count base cursor base_eq
              (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq)).2
          Comp.invoke fun _=>fillSFMPackedComponents updated.state updated.roots parameters sizeWord
            updated.nextBase updated.nextCount updated.nextCursor size_eq updated.nodes_eq updated.padded_eq
            widthBound nextBase nextCursor
    else Comp.pure (some ⟨state,roots,count⟩)
termination_by slots-base
decreasing_by
  have widthPositive := parameters.positive.1
  have before : base<slots := by rw [size_eq] at activeWord;exact activeWord
  have after : updated.nextBase=base+parameters.width := updated.base_eq
  omega

end SSSP.Primitives
