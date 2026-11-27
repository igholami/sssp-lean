import SSSP.Auxiliary.OwnerProtectedState
import SSSP.Auxiliary.OwnerPhysicalMonotonic
import SSSP.Auxiliary.OwnerRegistrationSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
structure OwnerGlobalGraph (I : OwnerSchedulerIndex D cert hmst) (m : Fin I.M)
    (st : OwnerSchedulerState D cert hmst I) : Prop where
  base : OwnerBaseOffersPosted D cert hmst I st
  external : OwnerExternalRelaxed D cert hmst I st
  before : OwnerExactBeforeMarker D cert hmst I st m
  lifecycle : OwnerProtectedLives D cert hmst I st

theorem ownerRegisterAtom_globalGraph (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (hr : OwnerStorageReady D cert hmst I st) (hg : OwnerGlobalGraph D cert hmst I m st) :
    OwnerGlobalGraph D cert hmst I m (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 := by
  exact ⟨ownerRegisterAtom_baseOffersPosted D cert hmst I f right z lo hi pos st hg.base,
    ownerRegisterAtom_externalRelaxed D cert hmst I f right z lo hi pos st hr hg.external,
    ownerRegisterAtom_exactBefore D cert hmst I f right z lo hi pos st m hg.before,
    ownerProtectedLives_preserved D cert hmst I hr
      (ownerRegisterAtom_stateDecrease D cert hmst I f right z lo hi pos st)
      (ownerRegisterAtom_statuses D cert hmst I f right z lo hi pos st) hg.lifecycle⟩

theorem ownerVisitAtomCell_globalGraph (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hc : OwnerCanonicalActivation D cert hmst I m cell)
    (hr : OwnerStorageReady D cert hmst I st) (hg : OwnerGlobalGraph D cert hmst I m st)
    (a : Fin I.A) (ha : I.familyOf a = cell.family)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (hready : OwnerCellReady D cert hmst I a cell.left (st.deadline a) s)
    (hprevious : ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s (I.localRoot a) cell.left)
    (hcap : ∀ x, targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ st.deadline a)
    (hw : cell.right = cell.left + I.width (I.familyOf a)) :
    OwnerGlobalGraph D cert hmst I m (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val ∧
    (∀ after, (ownerVisitAtomCell D cert hmst I a cell.left cell.right st).val.localState a = some after →
      ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh after (I.localRoot a) cell.right) := by
  have hadv := ownerVisitAtomCell_stateAdvance D cert hmst I a cell.left cell.right hw st s hs hready
  have hprotected := ownerVisitAtomCell_protected D cert hmst I st m cell hc hg.before hg.external hg.base
    hr hg.lifecycle a ha s hs hready hprevious hcap
  exact ⟨⟨ownerBaseOffersPosted_advance D cert hmst I hadv hg.base,
    ownerVisitAtomCell_externalRelaxed D cert hmst I a cell.left cell.right hw st hr hg.external s hs hready,
    ownerExactBeforeMarker_advance D cert hmst I hadv m hg.before,hprotected.1⟩,hprotected.2⟩
end SSSP.Auxiliary
