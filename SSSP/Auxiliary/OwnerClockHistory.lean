import SSSP.Auxiliary.OwnerActivationTemporal
import SSSP.Auxiliary.OwnerActivationPredecessor
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def OwnerActivationLogValid (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F)) : Prop :=
  ∀ m cell, (m,cell) ∈ events → cell ∈ I.activations m

def OwnerClockHistory (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ) : Prop :=
  ∀ a, eligible a →
    (clock a = 0 ∧ ∀ m cell, (m,cell) ∈ events → cell.family ≠ I.familyOf a) ∨
    ∃ m cell, (m,cell) ∈ events ∧ cell.family = I.familyOf a ∧ clock a = cell.right ∧
      ∀ n other, (n,other) ∈ events → other.family = I.familyOf a →
        I.markerOrder.idxOf n ≤ I.markerOrder.idxOf m

theorem ownerActivation_before_window (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m n : Fin I.M)
    (previous current : OwnerFamilyActivation I.F)
    (hp : previous ∈ I.activations m) (hn : current ∈ I.activations n)
    (hf : previous.family = current.family) (horder : I.markerOrder.idxOf m < I.markerOrder.idxOf n) :
    previous.right ≤ current.left := by
  obtain ⟨j,hj,hlj,hrj,hhj,hmj⟩ := (hc.activation_iff m previous).mp hp
  obtain ⟨k,hk,hlk,hrk,hhk,hmk⟩ := (hc.activation_iff n current).mp hn
  rw [hf] at hmj
  have h := ownerFamilyMarker_frontier D cert hmst I current.family j k m n hmj hmk horder
  have hreal : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
  rw [hrj,hlj,hf,hlk]
  have hw := I.width_pos current.family
  nlinarith

theorem ownerActivation_right_mono (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m n : Fin I.M)
    (previous current : OwnerFamilyActivation I.F)
    (hp : previous ∈ I.activations m) (hn : current ∈ I.activations n)
    (hf : previous.family = current.family) (horder : I.markerOrder.idxOf m ≤ I.markerOrder.idxOf n) :
    previous.right ≤ current.right := by
  obtain ⟨j,hj,hlj,hrj,hhj,hmj⟩ := (hc.activation_iff m previous).mp hp
  obtain ⟨k,hk,hlk,hrk,hhk,hmk⟩ := (hc.activation_iff n current).mp hn
  rw [hf] at hmj
  have hjk : j ≤ k := by
    by_contra h
    have hback := ownerFamilyMarker_order D cert hmst I current.family k j n m hmk hmj (by omega)
    omega
  have hreal : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  rw [hrj,hlj,hf,hrk,hlk]
  exact add_le_add (mul_le_mul_of_nonneg_right hreal (I.width_pos _).le) (le_refl _)

/-- Static calendar completeness and actual activation history determine the
next persistent frontier; no runtime label or posting-time premise is used. -/
theorem ownerClockHistory_next_left (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (hv : OwnerActivationLogValid D cert hmst I events)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (hh : OwnerClockHistory D cert hmst I events eligible clock)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F) (hm : cell ∈ I.activations m)
    (hearlier : ∀ n prev, prev ∈ I.activations n → I.markerOrder.idxOf n < I.markerOrder.idxOf m → (n,prev) ∈ events)
    (hfamily : ∀ n prev, (n,prev) ∈ events → prev.family = cell.family → I.markerOrder.idxOf n < I.markerOrder.idxOf m)
    (a : Fin I.A) (ha : eligible a) (haf : I.familyOf a = cell.family) : clock a = cell.left := by
  obtain ⟨j,hj,hl,hr,hhorizon,hraw⟩ := (hc.activation_iff m cell).mp hm
  rcases hh a ha with hz | ⟨last,prev,hmem,hf,hclock,hlast⟩
  · by_cases hj0 : j = 0
    · rw [hz.1,hl,hj0]
      simp
    · obtain ⟨previous,hprevious,horder,hbetween⟩ := ownerActivation_predecessor D cert hmst I hc cell.family j m
        (by omega) hj (by simpa only [hl] using hhorizon) hraw
      have he := hearlier previous _ hprevious horder
      exact False.elim (hz.2 previous _ he haf.symm)
  · have hfc : prev.family = cell.family := hf.trans haf
    have hlt := hfamily last prev hmem hfc
    have hupper := ownerActivation_before_window D cert hmst I hc last m prev cell (hv last prev hmem) hm hfc hlt
    by_cases hj0 : j = 0
    · exact False.elim (ownerFamilyMarker_zero_first D cert hmst I hc cell.family m (by simpa only [hj0] using hraw)
        last prev (hv last prev hmem) hfc hlt)
    · obtain ⟨previous,hprevious,horder,hbetween⟩ := ownerActivation_predecessor D cert hmst I hc cell.family j m
        (by omega) hj (by simpa only [hl] using hhorizon) hraw
      have he := hearlier previous _ hprevious horder
      have hle := hlast previous _ he haf.symm
      have hlower := ownerActivation_right_mono D cert hmst I hc previous last _ prev hprevious
        (hv last prev hmem) hfc.symm hle
      have hcast : ((j-1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        have hnat : j-1+1 = j := by omega
        exact_mod_cast hnat
      have hprevright : (((j-1 : ℕ) : ℝ) * I.width cell.family + I.width cell.family) = cell.left := by
        calc
          _ = (((j-1 : ℕ) : ℝ) + 1) * I.width cell.family := by ring
          _ = (j : ℝ) * I.width cell.family := by rw [hcast]
          _ = cell.left := hl.symm
      rw [hprevright] at hlower
      rw [hclock]
      exact le_antisymm hupper hlower
theorem ownerClockHistory_nil (I : OwnerSchedulerIndex D cert hmst) :
    OwnerClockHistory D cert hmst I [] (fun _ => True) (fun _ => 0) := by
  intro a ha
  exact Or.inl ⟨rfl,fun m cell h => by cases h⟩

theorem ownerClockHistory_step (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (eligible eligible' : Fin I.A → Prop) (clock clock' : Fin I.A → ℝ)
    (hh : OwnerClockHistory D cert hmst I events eligible clock)
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (horder : ∀ n other, (n,other) ∈ events → I.markerOrder.idxOf n ≤ I.markerOrder.idxOf m)
    (hfamily : ∀ a, eligible' a → I.familyOf a = cell.family → clock' a = cell.right)
    (houtside : ∀ a, I.familyOf a ≠ cell.family → clock' a = clock a ∧ (eligible' a ↔ eligible a)) :
    OwnerClockHistory D cert hmst I (events ++ [(m,cell)]) eligible' clock' := by
  intro a ha
  by_cases hf : I.familyOf a = cell.family
  · right
    refine ⟨m,cell,List.mem_append_right _ (List.mem_singleton_self _),hf.symm,hfamily a ha hf,?_⟩
    intro n other he ho
    rcases List.mem_append.mp he with he | he
    · exact horder n other he
    · have heq := List.mem_singleton.mp he
      cases heq
      exact le_refl _
  · have ho := houtside a hf
    rcases hh a (ho.2.mp ha) with hz | ⟨last,prev,hmem,hfprev,hclock,hlast⟩
    · left
      refine ⟨ho.1.trans hz.1,?_⟩
      intro n other he
      rcases List.mem_append.mp he with he | he
      · exact hz.2 n other he
      · have heq := List.mem_singleton.mp he
        cases heq
        exact Ne.symm hf
    · right
      refine ⟨last,prev,List.mem_append_left _ hmem,hfprev,ho.1.trans hclock,?_⟩
      intro n other he ho
      rcases List.mem_append.mp he with he | he
      · exact hlast n other he ho
      · have heq := List.mem_singleton.mp he
        cases heq
        exact False.elim (hf ho.symm)

end SSSP.Auxiliary
