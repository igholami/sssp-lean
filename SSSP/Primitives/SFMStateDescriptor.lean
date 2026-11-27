import SSSP.Primitives.SFMDescriptorArenaOperations
import SSSP.Primitives.SFMDescriptorCost

/-! Actual descriptor append and endpoint installation in the retained SFM
frame. Fuel is a supplied, already computed word; height appears only in the
geometry/cost certificates. The returned prefix and endpoints are consumed.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] def withArena {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (arena : RegisterDescriptorArena capacity slots state.layout.nodes state.arenaCapacity live)
    (contentsSpan : arena.contents.table.span=state.arena.contents.table.span)
    (beginSpan : arena.begin.table.span=state.arena.begin.table.span)
    (finishSpan : arena.finish.table.span=state.arena.finish.table.span) :
    RegisterDyadicState capacity slots k live := {
  state with arena := arena
             memory_disjoint := by
               simpa only [contentsSpan,beginSpan,finishSpan] using state.memory_disjoint }

noncomputable def appendDescriptor {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots)
    (root : Fin state.layout.nodes) (lower upper fuel : ℕ) {base height : ℕ}
    (tree : state.layout.routing.CompleteTree root base height) (fuel_eq : fuel=height+1) :
    Comp (Option (RegisterDyadicState capacity slots k live)) :=
  (Comp.wordAdd state.arena.contents.table.written 0).bindCertified fun start hstart =>
  (Comp.invoke fun _=>buildRegisterDescriptor state.layout.routing lower upper fuel root state.arena.contents).bindCertified fun result hresult =>
  (Comp.branchValue result).bindCertified fun selected hselected =>
    match selected with
    | none => Comp.pure none
    | some contents => by
      have success : (buildRegisterDescriptor state.layout.routing lower upper (height+1) root state.arena.contents).val=some contents := by
        have he := hresult.symm.trans hselected.symm
        simpa only [Comp.invoke_val,fuel_eq] using he
      have properties := buildRegisterDescriptor_properties state.layout.routing lower upper height root base tree
        state.arena.contents contents success
      let extended := state.arena.extended contents properties.2
      exact (Comp.wordAdd contents.table.written 0).bindCertified fun finish hfinish =>
        have hs : start≤state.arenaCapacity := by
          rw [hstart,Comp.wordAdd_val,Nat.add_zero]
          exact state.arena.contents.table.written_le
        have hf : finish≤state.arenaCapacity := by
          rw [hfinish,Comp.wordAdd_val,Nat.add_zero]
          exact contents.table.written_le
        have ordered : start≤finish := by
          rw [hstart,hfinish,Comp.wordAdd_val,Comp.wordAdd_val,Nat.add_zero,Nat.add_zero]
          exact properties.2
        have readable : finish≤extended.contents.table.written := by
          rw [hfinish,Comp.wordAdd_val,Nat.add_zero]
          exact le_rfl
        (extended.store id ⟨start,by omega⟩ ⟨finish,by omega⟩ ordered readable).bindCertified fun installed hinstalled =>
          have contentSpan : installed.contents.table.span=state.arena.contents.table.span := by
            rw [hinstalled,RegisterDescriptorArena.store_contents]
            exact properties.1
          have beginSpan : installed.begin.table.span=state.arena.begin.table.span := by
            rw [hinstalled,RegisterDescriptorArena.store_begin_span]
            rfl
          have finishSpan : installed.finish.table.span=state.arena.finish.table.span := by
            rw [hinstalled,RegisterDescriptorArena.store_finish_span]
            rfl
          Comp.pure (some (state.withArena installed contentSpan beginSpan finishSpan))

end RegisterDyadicState
end SSSP.Primitives
