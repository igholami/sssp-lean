import SSSP.Primitives.SFMPackedComponentParameters
import SSSP.Primitives.SFMPackedTreeArithmetic
import SSSP.Primitives.SFMPackedWordOps
import SSSP.Primitives.SFMStateRouting
import SSSP.Primitives.SFMComponentInitialization
import SSSP.Primitives.SFMComponentRebuildRouting
import SSSP.Primitives.RegisterDyadicOperations

/-! One executed packed-forest initialization step. The supplied counters
are live word registers; arithmetic identities and routing certificates are
erased. Both the populated routing arrays and initialized descriptor arrays
flow into the returned state, together with the stored component root. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
namespace SSSP.Primitives
open SSSP.Model

structure SFMPackedStepResult {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (base count cursor : ℕ) (parameters : SFMPackedComponentParameters) where
  state : RegisterDyadicState capacity slots k live
  roots : SFMHandleColumn capacity slots (4*slots) live
  nextBase : ℕ
  nextCount : ℕ
  nextCursor : ℕ
  base_eq : nextBase=base+parameters.width
  count_eq : nextCount=count+1
  cursor_eq : nextCursor=cursor+parameters.nodeCount
  nodes_eq : state.layout.nodes=4*slots
  padded_eq : state.layout.padded=2*slots

noncomputable def fillSFMPackedStep {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters) (sizeWord base count cursor : ℕ)
    (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (padded_eq : state.layout.padded=2*slots) (widthBound : parameters.width≤2*slots)
    (base_eq : base=count*parameters.width) (cursor_eq : cursor=count*parameters.nodeCount)
    (active : base<sizeWord) :
    Comp (Option (SFMPackedStepResult (capacity:=capacity) (slots:=slots) (k:=k) (live:=live)
      base count cursor parameters)) := by
  have activeSlots : base<slots := by rw [size_eq] at active;exact active
  have room := packedTree_room slots parameters.width count base cursor parameters.positive.1
    widthBound base_eq (by rw [parameters.nodeCount_eq] at cursor_eq;exact cursor_eq) activeSlots
  let root : Fin state.layout.nodes := ⟨cursor,by rw [nodes_eq];exact room.2.2.2⟩
  have interval : base+parameters.width≤state.layout.padded := by rw [padded_eq];exact room.1
  have nodeRoom : root.val+(2*parameters.width-1)≤state.layout.nodes := by change cursor+(2*parameters.width-1)≤state.layout.nodes;rw [nodes_eq];exact room.2.1
  let populated := state.populateRouting root base parameters.width (by have h:=parameters.positive.1;omega)
    ⟨parameters.height,parameters.width_eq⟩ interval nodeRoom
  have tree := state.populateRouting_complete_of_eq root base parameters.width parameters.height
    (by have h:=parameters.positive.1;omega) parameters.width_eq interval nodeRoom
  let nextBase := Comp.wordAdd base parameters.width
  let high := packedWordMin nextBase.val sizeWord
  have highBound : high.val≤slots := by rw [packedWordMin_val,size_eq];exact Nat.min_le_right _ _
  let owner : Fin slots := ⟨base,activeSlots⟩
  let upper : Fin (slots+1) := ⟨high.val,by omega⟩
  let initialized := Comp.invoke fun _=>populated.val.initializeComponent owner upper root parameters.fuel tree parameters.fuel_eq
  let continuation : Comp (Option (SFMPackedStepResult (capacity:=capacity) (slots:=slots) (k:=k) (live:=live) base count cursor parameters)) :=
    (Comp.branchValue initialized.val).bindCertified fun chosen hchosen=>
      match chosenEq : chosen with
      | none=>Comp.pure none
      | some updated=>
        have run : (populated.val.initializeComponent owner upper root parameters.fuel tree parameters.fuel_eq).val=some updated := by
          simpa only [initialized,Comp.invoke_val,Comp.branchValue_val] using hchosen.symm
        have layout := populated.val.rebuildComponent_routing owner upper root parameters.fuel tree parameters.fuel_eq
          owner.val upper.val updated run
        have newNodes : updated.layout.nodes=4*slots := by rw [layout];exact nodes_eq
        have newPadded : updated.layout.padded=2*slots := by rw [layout];exact padded_eq
        let component : Fin slots := ⟨count,room.2.2.1⟩
        let storedRoot : Fin (4*slots) := ⟨cursor,room.2.2.2⟩
        Comp.bind (Comp.invoke fun _=>roots.write component storedRoot) fun written=>
        (Comp.wordAdd count 1).bindCertified fun nextCount hcount=>
        (Comp.wordAdd cursor parameters.nodeCount).bindCertified fun nextCursor hcursor=>
          Comp.pure (some {
            state:=updated,roots:=written,nextBase:=nextBase.val,nextCount:=nextCount,nextCursor:=nextCursor
            base_eq:=Comp.wordAdd_val _ _,count_eq:=hcount,cursor_eq:=hcursor
            nodes_eq:=newNodes,padded_eq:=newPadded })
  exact {val:=continuation.val,trace:=populated.trace++nextBase.trace++high.trace++initialized.trace++continuation.trace}

end SSSP.Primitives
