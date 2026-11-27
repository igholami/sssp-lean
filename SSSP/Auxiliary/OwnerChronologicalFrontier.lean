import SSSP.Auxiliary.OwnerPostingChronology
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Each proof clock is zero or the right endpoint of an actual receiving
family cell at a marker no later than the marker currently being interpreted. -/
def OwnerClockProvenance (I : OwnerSchedulerIndex D cert hmst) (current : Fin I.M)
    (clock : Fin I.A → ℝ) : Prop :=
  ∀ a, clock a = 0 ∨ ∃ previous cell, cell ∈ I.activations previous ∧
    cell.family = I.familyOf a ∧ clock a = cell.right ∧
    I.markerOrder.idxOf previous ≤ I.markerOrder.idxOf current

theorem ownerClockProvenance_zero (I : OwnerSchedulerIndex D cert hmst) (current : Fin I.M) :
    OwnerClockProvenance D cert hmst I current (fun _ => 0) := fun _ => Or.inl rfl

theorem ownerClockProvenance_mono (I : OwnerSchedulerIndex D cert hmst) (current next : Fin I.M)
    (clock : Fin I.A → ℝ) (hc : OwnerClockProvenance D cert hmst I current clock)
    (hnext : I.markerOrder.idxOf current ≤ I.markerOrder.idxOf next) :
    OwnerClockProvenance D cert hmst I next clock := by
  intro a
  rcases hc a with h | ⟨previous,cell,hm,hf,ht,hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨previous,cell,hm,hf,ht,hr.trans hnext⟩

theorem ownerClockProvenance_update (I : OwnerSchedulerIndex D cert hmst) (current : Fin I.M)
    (clock : Fin I.A → ℝ) (hc : OwnerClockProvenance D cert hmst I current clock)
    (a : Fin I.A) (cell : OwnerFamilyActivation I.F) (hm : cell ∈ I.activations current)
    (hf : cell.family = I.familyOf a) :
    OwnerClockProvenance D cert hmst I current (Function.update clock a cell.right) := by
  intro b
  by_cases hb : b = a
  · subst b
    exact Or.inr ⟨current,cell,hm,hf,Function.update_self _ _ _,le_refl _⟩
  · rw [Function.update_of_ne hb]
    exact hc b

/-- Actual marker chronology proves the timestamp bound needed to preserve a
receiver's clipping frontier, including receivers advanced earlier at this marker. -/
theorem ownerRetained_clock_bound (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (current : Fin I.M)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I current clock)
    {u v : Fin (auxGraph D cert).n} {e : Fin (auxGraph D cert).m} {d : ℝ}
    (hr : interatomOfferRetained D cert u v e d)
    (source : OwnerFamilyActivation I.F) (hsource : source ∈ I.activations current)
    (hsfamily : I.familyOf (I.atomOfVertex u hr.1) = source.family)
    (hlo : source.left ≤ d) (hhi : d < source.right) :
    clock (I.atomOfVertex v hr.2.1) ≤ d + (auxGraph D cert).w e := by
  rcases hclock (I.atomOfVertex v hr.2.1) with hzero | ⟨previous,cell,hm,hf,ht,hbefore⟩
  · rw [hzero]
    have hz := hr.2.2.2.2.2.1
    have hw := (auxGraph D cert).w_pos e
    linarith
  · rw [ht]
    exact ownerRetained_nonretroactive D cert hmst I hc hr current previous source cell
      hsource hm hbefore hsfamily hf.symm hlo hhi

/-- Every offer actually produced by the retained-exit filter is nonretroactive
at its receiving atom's constructed proof clock. -/
theorem ownerCheckExit_clock_bound (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (current : Fin I.M)
    (clock : Fin I.A → ℝ) (hclock : OwnerClockProvenance D cert hmst I current clock)
    (u : Fin (auxGraph D cert).n) (e : Fin (auxGraph D cert).m) (d : ℝ)
    (he : e ∈ (auxGraph D cert).adj u)
    (source : OwnerFamilyActivation I.F) (hsource : source ∈ I.activations current)
    (hsfamily : ∀ hu : u ≠ auxRoot D cert, I.familyOf (I.atomOfVertex u hu) = source.family)
    (hlo : source.left ≤ d) (hhi : d < source.right)
    (v : Fin (auxGraph D cert).n) (value : ℝ) (hv : v ≠ auxRoot D cert)
    (hcheck : (checkOwnerExit D cert I.exitIndex u e d).val = some (v,value)) :
    clock (I.atomOfVertex v hv) ≤ value := by
  classical
  rw [checkOwnerExit_val D cert I.exitIndex u e d he] at hcheck
  split_ifs at hcheck with hr
  cases hcheck
  exact ownerRetained_clock_bound D cert hmst I hc current clock hclock hr source hsource
    (hsfamily hr.1) hlo hhi

end SSSP.Auxiliary
