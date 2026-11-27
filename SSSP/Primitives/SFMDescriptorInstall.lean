import SSSP.Primitives.SFMDescriptorFold

/-! Finish a descriptor using its actual retained endpoints and node-ID stream.
Cached minima stay signed-register payloads throughout the owner fold and the
four scalar output stores. Empty/malformed descriptors return failure.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
namespace RegisterDyadicState

@[inline] def withDescriptorCache {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live)
    (minimum : RegisterKeyColumns capacity slots k live)
    (high : SFMHandleColumn capacity slots (slots+1) live)
    (finiteSpan : minimum.finite.span=state.descriptorMinimum.finite.span)
    (positiveSpan : minimum.positive.span=state.descriptorMinimum.positive.span)
    (negativeSpan : minimum.negative.span=state.descriptorMinimum.negative.span)
    (indexSpan : minimum.index.span=state.descriptorMinimum.index.span)
    (highSpan : high.table.span=state.descriptorHigh.table.span) :
    RegisterDyadicState capacity slots k live := {
  state with descriptorMinimum := minimum
             descriptorHigh := high
             memory_disjoint := by
               simpa only [finiteSpan,positiveSpan,negativeSpan,indexSpan,highSpan] using state.memory_disjoint }

@[inline] noncomputable def storeDescriptorCache {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) : Comp (RegisterDyadicState capacity slots k live) :=
  (Comp.invoke fun _=>state.descriptorMinimum.write id best).bindCertified fun minimum hminimum =>
  (Comp.invoke fun _=>state.descriptorHigh.write id high).bindCertified fun upper hupper =>
    have hf : minimum.finite.span=state.descriptorMinimum.finite.span := by
      rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_finite_span]
    have hp : minimum.positive.span=state.descriptorMinimum.positive.span := by
      rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_positive_span]
    have hn : minimum.negative.span=state.descriptorMinimum.negative.span := by
      rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_negative_span]
    have hi : minimum.index.span=state.descriptorMinimum.index.span := by
      rw [hminimum,Comp.invoke_val,RegisterKeyColumns.write_index_span]
    have hu : upper.table.span=state.descriptorHigh.table.span := by
      rw [hupper,Comp.invoke_val,SFMHandleColumn.write_span]
    Comp.pure (state.withDescriptorCache minimum upper hf hp hn hi hu)

theorem storeDescriptorCache_cost {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1))
    (best : RegisterKeyEntry k) : (state.storeDescriptorCache id high best).cost≤28 := by
  have h:=RegisterKeyColumns.write_cost state.descriptorMinimum id best
  simp only [storeDescriptorCache,Comp.bindCertified_cost,Comp.invoke_cost,SFMHandleColumn.write_cost,Comp.pure_cost]
  omega

noncomputable def finishDescriptor {capacity slots k : ℕ} {live : List (ScalarSpan capacity)}
    (state : RegisterDyadicState capacity slots k live) (id : Fin slots) (high : Fin (slots+1)) :
    Comp (Option (RegisterDyadicState capacity slots k live)) :=
  (Comp.invoke fun _=>state.arena.begin.read id).bindCertified fun start hstart =>
  (Comp.invoke fun _=>state.arena.finish.read id).bindCertified fun finish hfinish =>
  (Comp.wordSub finish.val start.val).bindCertified fun width hwidth =>
    have hs : start=state.arena.begin.view id := hstart.trans (SFMHandleColumn.read_val _ _)
    have hf : finish=state.arena.finish.view id := hfinish.trans (SFMHandleColumn.read_val _ _)
    have bounded : start.val+width≤state.arena.contents.table.written := by
      rw [hwidth,Comp.wordSub_val,hs,hf]
      have valid:=state.arena.interval id.val id.isLt
      change (state.arena.begin.view id).val≤(state.arena.finish.view id).val ∧
        (state.arena.finish.view id).val≤state.arena.contents.table.written at valid
      omega
    Comp.bind (Comp.invoke fun _=>state.foldDescriptorNodes id start.val width none bounded) fun folded =>
    Comp.bind (Comp.branchValue folded.2) fun selected =>
      match selected with
      | none => Comp.pure none
      | some best =>
        Comp.bind (folded.1.storeDescriptorCache id high best) fun installed=>Comp.pure (some installed)

end RegisterDyadicState
end SSSP.Primitives
