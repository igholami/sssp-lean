import SSSP.Auxiliary.OwnerFamilyCost
import SSSP.Auxiliary.OwnerActivationTemporal
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerRunActivation_temporal_cost (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (ht : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (hphase : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right [] (st.pieces cell.family) eligible clock)
    (hfamily : OwnerFamilyStateInv D cert hmst I st)
    (lcuts : ∀ a : Fin I.A, Finset ℕ) (ghost : OwnerCostGhosts D cert hmst I)
    (hl : OwnerLocalCostInv D cert hmst I st lcuts ghost)
    (hr : OwnerClipReadyFor D cert hmst I eligible clock st ghost)
    (hu : OwnerUnregisteredUnclipped D cert hmst I st ghost) :
    let call := ownerRunActivation D cert hmst I cell st
    OwnerFamilyCostPost D cert hmst I m cell eligible clock st
      (call.val.pieces cell.family,call.val) (call.cost : ℝ)
      (ownerTotalResource D cert hmst I st ghost + 50000 * (ownerActivation_history D cert hmst I cell st).length + 2) := by
  obtain ⟨cuts,hs,hp,hb,hunopened⟩ := hfamily
  let res := (ownerScanFamily D cert hmst I cell.family cell.left cell.right
    (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st).val
  have hpost := ownerScanFamily_temporal_cost D cert hmst I hc m cell hcell eligible clock st
    (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st cuts eligible clock ht hphase hs
    (by simpa using hp cell.family) (by simpa using hb cell.family)
    (le_trans (hp cell.family).cursorWork_le (by omega)) (fun _ _ => ⟨rfl,Iff.rfl⟩)
    (ownerStateDecrease_advance D cert hmst I (OwnerStateDecrease.refl D cert hmst I st)) lcuts ghost hl hr hu
  obtain ⟨eligible',clock',lcuts',ghost',ht',hphase',houtside,hadvance,hl',hr',hu',hcost⟩ := hpost
  change OwnerFamilyCostPost D cert hmst I m cell eligible clock st
    (({res.2 with pieces := Function.update res.2.pieces cell.family res.1}).pieces cell.family,
      {res.2 with pieces := Function.update res.2.pieces cell.family res.1})
    ((ownerRunActivation D cert hmst I cell st).cost : ℝ) _
  refine ⟨eligible',clock',lcuts',ghost',ownerTemporal_pieces_update D cert hmst I m eligible' clock' res.2 ht' _,?_,
    houtside,hadvance,hl',hr',hu',?_⟩
  · simpa only [Function.update_self] using hphase'
  · have he : ownerTotalResource D cert hmst I
        {res.2 with pieces := Function.update res.2.pieces cell.family res.1} ghost' =
        ownerTotalResource D cert hmst I res.2 ghost' := rfl
    rw [he]
    have hc : (ownerRunActivation D cert hmst I cell st).cost =
        2 + (ownerScanFamily D cert hmst I cell.family cell.left cell.right
          (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st).cost := by
      simp only [ownerRunActivation,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
      omega
    rw [hc]
    change _ + _ ≤ ownerTotalResource D cert hmst I st ghost + 50000 *
      (ownerScanFamily_history D cert hmst I cell.family cell.left cell.right (4 * I.familySize cell.family + 2)
        (st.pieces cell.family) st).length + 2
    push_cast
    linarith
end SSSP.Auxiliary
