import SSSP.Auxiliary.OwnerClockHistory
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

def ownerActivationEvents (I : OwnerSchedulerIndex D cert hmst) :
    List (Fin I.M × OwnerFamilyActivation I.F) :=
  I.markerOrder.flatMap fun m => (I.activations m).map fun cell => (m,cell)

def OwnerEventPrecedes (I : OwnerSchedulerIndex D cert hmst)
    (a b : Fin I.M × OwnerFamilyActivation I.F) : Prop :=
  I.markerOrder.idxOf a.1 < I.markerOrder.idxOf b.1 ∨
    (a.1 = b.1 ∧ a.2.family ≠ b.2.family)

structure OwnerActivationSequence (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F)) : Prop where
  valid : OwnerActivationLogValid D cert hmst I events
  complete : ∀ m cell, cell ∈ I.activations m → (m,cell) ∈ events
  ordered : events.Pairwise (OwnerEventPrecedes D cert hmst I)

private theorem markerOrder_pairwise (I : OwnerSchedulerIndex D cert hmst) :
    I.markerOrder.Pairwise (fun m n => I.markerOrder.idxOf m < I.markerOrder.idxOf n) := by
  have hn : I.markerOrder.Nodup := I.markerOrder_perm.nodup_iff.mpr (List.nodup_finRange _)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa only [hn.idxOf_getElem] using hij

private theorem activationEvents_pairwise (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (markers : List (Fin I.M))
    (ho : markers.Pairwise (fun m n => I.markerOrder.idxOf m < I.markerOrder.idxOf n)) :
    (markers.flatMap fun m => (I.activations m).map fun c => (m,c)).Pairwise (OwnerEventPrecedes D cert hmst I) := by
  induction markers with
  | nil => simp
  | cons m rest ih =>
    have hsplit := List.pairwise_cons.mp ho
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨?_,ih hsplit.2,?_⟩
    · rw [List.pairwise_map]
      exact (hc.distinct_families m).imp (fun h => Or.inr ⟨rfl,h⟩)
    · intro a ha b hb
      obtain ⟨c,hc,he⟩ := List.mem_map.mp ha
      subst a
      obtain ⟨n,hn,hnb⟩ := List.mem_flatMap.mp hb
      obtain ⟨d,hd,he⟩ := List.mem_map.mp hnb
      subst b
      exact Or.inl (hsplit.1 n hn)

theorem ownerActivationEvents_sequence (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    OwnerActivationSequence D cert hmst I (ownerActivationEvents D cert hmst I) := by
  refine ⟨?_,?_,activationEvents_pairwise D cert hmst I hc I.markerOrder (markerOrder_pairwise D cert hmst I)⟩
  · intro m cell h
    obtain ⟨n,hn,hcell⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hcell
    cases he
    exact hc
  · intro m cell hcell
    apply List.mem_flatMap.mpr
    refine ⟨m,I.markerOrder_perm.mem_iff.mpr (List.mem_finRange m),?_⟩
    exact List.mem_map.mpr ⟨cell,hcell,rfl⟩

/-- Every activation at a strictly earlier marker belongs to the already
processed prefix of the actual activation sequence. -/
theorem ownerActivationSequence_earlier (I : OwnerSchedulerIndex D cert hmst)
    (events : List (Fin I.M × OwnerFamilyActivation I.F))
    (h : OwnerActivationSequence D cert hmst I events)
    (pre rest : List (Fin I.M × OwnerFamilyActivation I.F))
    (m : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (heq : events = pre ++ (m,cell) :: rest)
    (n : Fin I.M) (other : OwnerFamilyActivation I.F) (ho : other ∈ I.activations n)
    (hbefore : I.markerOrder.idxOf n < I.markerOrder.idxOf m) : (n,other) ∈ pre := by
  have hm := h.complete n other ho
  rw [heq,List.mem_append,List.mem_cons] at hm
  rcases hm with hm | hm | hm
  · exact hm
  · cases hm
    omega
  · have hp := (List.pairwise_append.mp (heq ▸ h.ordered)).2.1
    have hx := (List.pairwise_cons.mp hp).1 _ hm
    rcases hx with hx | hx
    · exact False.elim (Nat.not_lt_of_ge hx.le hbefore)
    · exact False.elim (by cases hx.1; omega)
end SSSP.Auxiliary
