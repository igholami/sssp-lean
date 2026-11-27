import SSSP.Auxiliary.OwnerFamilyTemporalFull
import SSSP.Auxiliary.OwnerFamilySchedule
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The persistent partition write changes no semantic evaluator invariant. -/
theorem ownerTemporal_pieces_update (I : OwnerSchedulerIndex D cert hmst)
    (m : Fin I.M) (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (h : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (pieces : ∀ f, List (EvalPiece (I.familySize f))) :
    OwnerTemporalInvariant D cert hmst I m eligible clock {st with pieces := pieces} := by
  exact ⟨⟨⟨h.numeric.storage.local_present,h.numeric.storage.family_present⟩,
    h.numeric.structural,h.numeric.unopened,h.numeric.lower,h.numeric.keys,h.numeric.keyClean,
    h.numeric.clean,h.numeric.feasible,h.numeric.localFeasible⟩,h.provenance,
    ⟨h.graph.base,h.graph.external,h.graph.before,h.graph.lifecycle⟩,h.frontiers,h.ready,h.cap,h.covered⟩

/-- A complete actual activation preserves the global temporal master, advances
its retained local frontiers, and preserves all earlier physical emissions. -/
theorem ownerRunActivation_temporal (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I)
    (ht : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (hphase : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right [] (st.pieces cell.family) eligible clock)
    (hfamily : OwnerFamilyStateInv D cert hmst I st) :
    OwnerFamilyTemporalFullPost D cert hmst I m cell eligible clock st
      ((ownerRunActivation D cert hmst I cell st).val.pieces cell.family,
        (ownerRunActivation D cert hmst I cell st).val) := by
  obtain ⟨cuts,hs,hp,hb,hu⟩ := hfamily
  let res := (ownerScanFamily D cert hmst I cell.family cell.left cell.right
    (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st).val
  have hpost := ownerScanFamily_temporal_full D cert hmst I hc m cell hcell eligible clock st
    (4 * I.familySize cell.family + 2) [] (st.pieces cell.family) st cuts eligible clock ht hphase hs
    (by simpa using hp cell.family) (by simpa using hb cell.family)
    (le_trans (hp cell.family).cursorWork_le (by omega)) (fun _ _ => ⟨rfl,Iff.rfl⟩)
    (ownerStateDecrease_advance D cert hmst I (OwnerStateDecrease.refl D cert hmst I st))
  obtain ⟨eligible',clock',ht',hphase',houtside,hadvance⟩ := hpost
  change OwnerFamilyTemporalFullPost D cert hmst I m cell eligible clock st
    (({res.2 with pieces := Function.update res.2.pieces cell.family res.1}).pieces cell.family,
      {res.2 with pieces := Function.update res.2.pieces cell.family res.1})
  refine ⟨eligible',clock',ownerTemporal_pieces_update D cert hmst I m eligible' clock' res.2 ht' _,?_,houtside,hadvance⟩
  simpa only [Function.update_self] using hphase'
end SSSP.Auxiliary
