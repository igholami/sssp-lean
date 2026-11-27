import SSSP.Auxiliary.OwnerGlobalLeases
import SSSP.Auxiliary.OwnerActivationTemporal
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- One complete actual activation spends its finite leases, including the
persistent partition write and the exact clocks supplied by its semantic post. -/
theorem ownerRunActivation_lease_count (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hcell : cell ∈ I.activations m)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) (st : OwnerSchedulerState D cert hmst I)
    (ht : OwnerTemporalInvariant D cert hmst I m eligible clock st)
    (hphase : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right [] (st.pieces cell.family) eligible clock)
    (hfamily : OwnerFamilyStateInv D cert hmst I st)
    (rows : OwnerLeaseRows D cert hmst I) (hrows : OwnerLeaseAnnotations D cert hmst I st rows)
    (eligible' : Fin I.A → Prop) (clock' : Fin I.A → ℝ)
    (hphase' : OwnerCursorPhases D cert hmst I cell.family cell.left cell.right
      ((ownerRunActivation D cert hmst I cell st).val.pieces cell.family).reverse [] eligible' clock')
    (houtside : ∀ a, I.familyOf a ≠ cell.family → clock' a = clock a) :
    let out := (ownerRunActivation D cert hmst I cell st).val
    ∃ rows', OwnerLeaseAnnotations D cert hmst I out rows' ∧
      (ownerHistoryWork D cert hmst (ownerActivation_history D cert hmst I cell st) : ℝ) +
        ownerGlobalLeasePotential D cert hmst I rows' clock' ≤
      ownerGlobalLeasePotential D cert hmst I rows clock +
        ownerHistoryRegistrationWeight D cert hmst I (ownerLeaseBirthWeight D cert hmst I)
          (ownerActivation_history D cert hmst I cell st) := by
  obtain ⟨cuts,hs,hp,hb,hu⟩ := hfamily
  have hcount := ownerScanFamily_lease_count D cert hmst I hc m cell hcell eligible clock st
    (4*I.familySize cell.family+2) [] (st.pieces cell.family) st cuts eligible clock ht hphase hs
    (by simpa using hp cell.family) (by simpa using hb cell.family)
    ((hp cell.family).cursorWork_le.trans (by omega)) (fun _ _ => ⟨rfl,Iff.rfl⟩)
    (ownerStateDecrease_advance D cert hmst I (OwnerStateDecrease.refl D cert hmst I st))
    [] (rows cell.family) rfl (hrows cell.family).1 (by intro p u h; cases h) (hrows cell.family).2
  obtain ⟨row,hmap,hvalid,hwork⟩ := hcount
  let raw := ownerScanFamily D cert hmst I cell.family cell.left cell.right
    (4*I.familySize cell.family+2) [] (st.pieces cell.family) st
  let out := (ownerRunActivation D cert hmst I cell st).val
  let rows' := Function.update rows cell.family row
  have hmapOut : row.map Prod.fst = out.pieces cell.family := by
    change row.map Prod.fst = Function.update raw.val.2.pieces cell.family raw.val.1 cell.family
    rw [Function.update_self]
    exact hmap
  have hvalidOut : OwnerLeaseRowsValid D cert hmst I out cell.family row := hvalid
  have hann : OwnerLeaseAnnotations D cert hmst I out rows' := by
    intro g
    by_cases hg : g = cell.family
    · subst g
      simp only [rows',Function.update_self]
      exact ⟨hmapOut,hvalidOut⟩
    · simp only [rows',Function.update_of_ne hg]
      constructor
      · rw [(hrows g).1]
        change st.pieces g = Function.update raw.val.2.pieces cell.family raw.val.1 g
        rw [Function.update_of_ne hg,ownerScanFamily_statePieces]
      · exact ownerRunActivation_leaseRows_valid_outside D cert hmst I cell st g hg (rows g) (hrows g).2
  have hbefore : ownerLeaseRowAtClock D cert hmst I cell.family clock (rows cell.family) =
      ownerLeaseRowPotential (I.width cell.family) cell.left (rows cell.family) := by
    apply ownerLeaseRowAtClock_uniform D cert hmst I cell.family clock cell.left _ (cuts cell.family)
    · rw [(hrows cell.family).1]
      exact hp cell.family
    · intro a ha
      apply (hphase.todo a _).2
      simpa only [(hrows cell.family).1] using ha
  obtain ⟨cuts',hs',hp',hb',hu'⟩ := ownerRunActivation_familyStateInv D cert hmst I cell st ⟨cuts,hs,hp,hb,hu⟩
  have hafter : ownerLeaseRowAtClock D cert hmst I cell.family clock' row =
      ownerLeaseRowPotential (I.width cell.family) cell.right row := by
    apply ownerLeaseRowAtClock_uniform D cert hmst I cell.family clock' cell.right row (cuts' cell.family)
    · rw [hmapOut]
      exact hp' cell.family
    · intro a ha
      apply hphase'.done a
      simpa only [List.reverse_reverse,hmapOut] using ha
  have hframe := ownerGlobalLeasePotential_update D cert hmst I rows clock clock' cell.family row houtside
  refine ⟨rows',hann,?_⟩
  simp only [ownerLeaseRowPotential_nil,zero_add] at hwork
  change (ownerHistoryWork D cert hmst (ownerActivation_history D cert hmst I cell st) : ℝ) +
    ownerLeaseRowPotential (I.width cell.family) cell.right row ≤
    ownerLeaseRowPotential (I.width cell.family) cell.left (rows cell.family) +
    ownerHistoryRegistrationWeight D cert hmst I (ownerLeaseBirthWeight D cert hmst I)
      (ownerActivation_history D cert hmst I cell st) at hwork
  rw [hbefore,hafter] at hframe
  dsimp only [rows'] at ⊢
  linarith

end SSSP.Auxiliary
