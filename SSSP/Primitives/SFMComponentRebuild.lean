import SSSP.Primitives.SFMStateDescriptor
import SSSP.Primitives.SFMDescriptorRefresh
import SSSP.Primitives.SFMDescriptorInstall

/-! Complete physical descriptor rebuild, with an explicit exposed scan interval. The
input frame already owns scalar storage and a populated routing tree. The
actual appended prefix is refreshed and folded, then its cache is installed;
no phase discards its computed arrays in favor of a semantic construction.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] noncomputable def rebuildComponent {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (root : Fin state.layout.nodes) (fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1)
    (clipLower clipUpper : ℕ) :
    Comp (Option (RegisterDyadicState capacity slots k live)) :=
  (Comp.wordAdd state.arena.contents.table.written 0).bindCertified fun start hstart =>
  Comp.bind (Comp.invoke fun _=>state.appendDescriptor id root id.val high.val fuel tree fuel_eq) fun appended =>
  Comp.bind (Comp.branchValue appended) fun selected =>
    match selected with
    | none => Comp.pure none
    | some extended =>
      (Comp.wordLe start extended.arena.contents.table.written).bindCertified fun ordered hordered =>
      (Comp.branchValue ordered).bindCertified fun chosen hchosen =>
        if safe : chosen=true then
          (Comp.wordSub extended.arena.contents.table.written start).bindCertified fun count hcount =>
            have begins : start≤extended.arena.contents.table.written :=
              of_decide_eq_true ((hordered.symm.trans hchosen.symm).trans safe)
            have bounded : start+count≤extended.arena.contents.table.written := by
              rw [hcount,Comp.wordSub_val]
              omega
            Comp.bind (Comp.invoke fun _=>extended.refreshDescriptorNodes clipLower clipUpper start count bounded) fun refreshed =>
            Comp.bind (Comp.branchValue refreshed) fun selected =>
              match selected with
              | none => Comp.pure none
              | some finished => Comp.invoke fun _=>finished.finishDescriptor id high
        else Comp.pure none

end RegisterDyadicState
end SSSP.Primitives
