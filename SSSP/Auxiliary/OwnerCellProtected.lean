import SSSP.Auxiliary.OwnerWitnessAvailability
import SSSP.Auxiliary.OwnerCellReady
import SSSP.Evaluation.VisitNodeProtected
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Due protected targets have an exact outstanding suffix inside their common
local root, derived from actual native posting and local arc relaxations. -/
theorem ownerRoot_availableSuffix (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hc : OwnerCanonicalActivation D cert hmst I m cell)
    (hbefore : OwnerExactBeforeMarker D cert hmst I st m)
    (hexit : OwnerExternalRelaxed D cert hmst I st)
    (hR : ∀ v, OwnerOfferPosted D cert hmst I st v (auxR D cert v))
    (hroot : ∀ e ∈ (auxGraph D cert).adj (auxRoot D cert),
      OwnerOfferPosted D cert hmst I st (ownerExitHead D cert (auxRoot D cert) e)
        ((auxGraph D cert).w e))
    (a : Fin I.A) (ha : I.familyOf a = cell.family)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (cuts : Finset ℕ) (hstruct : StructInv (I.bundle a).onh cuts s (fun _ => False))
    (hf : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] s)
    (hlife : ProtectedLifecycle (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s)
    (y : Fin (I.bundle a).cap.D.N) (hy : (ownerIdealSeeded D cert hmst I a).Protected y)
    (hdue : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj y) < (cell.right : WithTop ℝ))
    (htop : s.emitted y = ⊤) :
    Nonempty (AvailableSuffix (ownerIdealSeeded D cert hmst I a) s (I.localRoot a) y) := by
  obtain ⟨w⟩ := hy
  have hreal : J_aux D cert ((I.bundle a).cap.D.proj y) < cell.right := by
    rw [ownerRoot_targetDist D cert] at hdue
    exact WithTop.coe_lt_coe.mp hdue
  have hpost := ownerIdeal_witness_posted D cert hmst I st m cell hc hbefore hexit hR hroot
    a ha s hs w hreal
  have hstay_all : ∀ {x y : Fin (I.bundle a).cap.D.N}
      (q : (I.bundle a).cap.D.Walk x y), StateGraph.Walk.StaysIn
      (fun z => (I.bundle a).onh.forest.IsAncestor (I.localRoot a) ((I.bundle a).onh.leaf z)) q := by
    intro x y q
    induction q with
    | nil x => exact I.localRoot_all a x
    | cons e hsrc hdst rest ih => exact ⟨I.localRoot_all a _,ih⟩
  have hstay := hstay_all w.walk
  apply availableSuffix_of_posted (ownerIdealSeeded D cert hmst I a) s
    ⟨hf.tent_feas,hf.emit_feas⟩ hlife.emitted_exact hstruct.emit_relaxed
    (I.localRoot a) w.walk w (.nil w.start)
  · simp only [StateGraph.Walk.len,zero_add]
  · exact hstay
  · exact htop
  · simpa only [StateGraph.Walk.len,add_zero] using hpost

/-- A real logged atom cell preserves protected lifecycle and resolves all
protected targets strictly before its right endpoint. -/
theorem ownerCell_local_protected (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hc : OwnerCanonicalActivation D cert hmst I m cell)
    (hbefore : OwnerExactBeforeMarker D cert hmst I st m)
    (hexit : OwnerExternalRelaxed D cert hmst I st)
    (hR : ∀ v, OwnerOfferPosted D cert hmst I st v (auxR D cert v))
    (hroot : ∀ e ∈ (auxGraph D cert).adj (auxRoot D cert),
      OwnerOfferPosted D cert hmst I st (ownerExitHead D cert (auxRoot D cert) e)
        ((auxGraph D cert).w e))
    (a : Fin I.A) (ha : I.familyOf a = cell.family)
    (s : OwnerLocalState D cert hmst I a) (hs : st.localState a = some s)
    (hr : OwnerCellReady D cert hmst I a cell.left (st.deadline a) s)
    (hlife : ProtectedLifecycle (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s)
    (hprevious : ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh s
      (I.localRoot a) cell.left)
    (hcap : ∀ y, targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj y) ≤ st.deadline a) :
    let result := (visitNodeLogged (I.evalAux a)
      ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
      (I.localRoot a) cell.left cell.right (st.deadline a) none (s,[])).val.1
    ProtectedLifecycle (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh result ∧
    ProtectedBefore (ownerIdealSeeded D cert hmst I a) (I.bundle a).onh result
      (I.localRoot a) cell.right := by
  obtain ⟨cuts,ghost,hstruct,hghost,hfeas,hclean,hclip,hlive⟩ := hr
  obtain ⟨j,hj,hleft,hright,hh,hmarker⟩ := hc
  have hwidth : cell.right = cell.left + I.width (I.familyOf a) := by rw [ha]; exact hright
  have hlt : cell.left < cell.right := by rw [hwidth]; linarith [I.width_pos (I.familyOf a)]
  let env : ClipEnv (I.bundle a).onh :=
    {cell := some (cell.left,cell.right)
     nu_le_cell := fun l h heq C hC => by
       cases Option.some.inj heq
       have hn := I.localUnits_le a C hC
       linarith}
  have hw : ValidWindow env cell.right (st.deadline a) none :=
    ⟨Or.inr (Or.inr ⟨cell.left,rfl⟩),fun l h heq => by cases Option.some.inj heq; exact le_refl _,
      fun _ h => by cases h⟩
  have havail : ∀ y, (ownerIdealSeeded D cert hmst I a).Protected y →
      (I.bundle a).onh.forest.IsAncestor (I.localRoot a) ((I.bundle a).onh.leaf y) →
      targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)] ((I.bundle a).cap.D.proj y) <
        (cell.right : WithTop ℝ) → s.emitted y = ⊤ →
      Nonempty (AvailableSuffix (ownerIdealSeeded D cert hmst I a) s (I.localRoot a) y) := by
    intro y hy hanc hd ht
    exact ownerRoot_availableSuffix D cert hmst I st m cell
      ⟨j,hj,hleft,hright,hh,hmarker⟩ hbefore hexit hR hroot a ha s hs cuts hstruct hfeas hlife y hy hd ht
  rw [visitNodeLogged_projection]
  exact visitNode_protected (ownerIdealSeeded D cert hmst I a) (I.evalAux a) env
    ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
    (I.localRoot a) cell.left cell.right (st.deadline a) none cuts s ghost (fun _ => False)
    (le_refl _) hlt hstruct hghost (fun h => h)
    (fun A hanc hne => False.elim (root_no_strict_anc _ (I.localRoot_mem a) A hanc hne))
    (fun A hanc hne => False.elim (root_no_strict_anc _ (I.localRoot_mem a) A hanc hne))
    (fun _ _ _ h => h)
    (fun w cp hw hc l h heq => by cases Option.some.inj heq; exact hclip w cp hw hc)
    hclean hw (fun sl ex ps h => ⟨trivial,(hlive sl ex ps h).1,(hlive sl ex ps h).2⟩)
    (fun h => hstruct.root_unopened_exact _ (I.localRoot_mem a) h)
    hfeas hlife hprevious havail (fun y _ => hcap y)
end SSSP.Auxiliary
