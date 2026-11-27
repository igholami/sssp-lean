import SSSP.Auxiliary.OwnerIndexGeometricBounds
import SSSP.Auxiliary.OwnerActivationCertificate
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def ownerActivationIndex (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hm : cell ∈ I.activations m) : ℕ :=
  ((hc.activation_iff m cell).mp hm).choose

theorem ownerActivationIndex_spec (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hm : cell ∈ I.activations m) :
    let j := ownerActivationIndex D cert hmst I hc m cell hm
    j < ownerFamilyCalendarCount D cert hmst I cell.family ∧
    cell.left = (j : ℝ) * I.width cell.family ∧
    cell.right = cell.left + I.width cell.family ∧
    cell.left ≤ familyHorizon D cert (I.familyID cell.family).1 (I.familyID cell.family).2 ∧
    OwnerFamilyMarker D cert hmst I cell.family j m :=
  ((hc.activation_iff m cell).mp hm).choose_spec

theorem ownerActivationIndex_bound (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) (hm : cell ∈ I.activations m) :
    ownerActivationIndex D cert hmst I hc m cell hm <
      familyScanCount D cert (I.familyID cell.family).1 (I.familyID cell.family).2 := by
  obtain ⟨hj,hl,hr,hh,hraw⟩ := ownerActivationIndex_spec D cert hmst I hc m cell hm
  have hd : (ownerActivationIndex D cert hmst I hc m cell hm : ℝ) ≤
      familyHorizon D cert (I.familyID cell.family).1 (I.familyID cell.family).2 / I.width cell.family := by
    apply (le_div_iff₀ (I.width_pos _)).mpr
    rwa [← hl]
  have hf := Nat.le_floor hd
  rw [I.width_eq] at hf
  exact Nat.lt_succ_of_le hf

/-- Each concrete activation-array entry has a different family/calendar-cell
pair. This counts the actual arrays, including all their marker buckets. -/
theorem ownerActivation_count_le (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    (∑ m : Fin I.M, (I.activations m).length) ≤
      ∑ f : Fin I.F, familyScanCount D cert (I.familyID f).1 (I.familyID f).2 := by
  classical
  let domain := Σ m : Fin I.M, Fin (I.activations m).length
  let codomain := Σ f : Fin I.F, Fin (familyScanCount D cert (I.familyID f).1 (I.familyID f).2)
  let cell : domain → OwnerFamilyActivation I.F := fun i => (I.activations i.1)[i.2.val]
  have hmem : ∀ i : domain, cell i ∈ I.activations i.1 := fun i => List.getElem_mem i.2.isLt
  let tag : domain → codomain := fun i =>
    ⟨(cell i).family,⟨ownerActivationIndex D cert hmst I hc i.1 (cell i) (hmem i),
      ownerActivationIndex_bound D cert hmst I hc i.1 (cell i) (hmem i)⟩⟩
  have hinj : Function.Injective tag := by
    intro i j heq
    have hf : (cell i).family = (cell j).family := congrArg Sigma.fst heq
    have hj : ownerActivationIndex D cert hmst I hc i.1 (cell i) (hmem i) =
        ownerActivationIndex D cert hmst I hc j.1 (cell j) (hmem j) :=
      congrArg (fun x : codomain => x.2.val) heq
    have hi := (ownerActivationIndex_spec D cert hmst I hc i.1 (cell i) (hmem i)).2.2.2.2
    have hjs := (ownerActivationIndex_spec D cert hmst I hc j.1 (cell j) (hmem j)).2.2.2.2
    have hpairs : ((cell i).family,ownerActivationIndex D cert hmst I hc i.1 (cell i) (hmem i)) =
        ((cell j).family,ownerActivationIndex D cert hmst I hc j.1 (cell j) (hmem j)) := Prod.ext hf hj
    have hcoords := congrArg (fun p : Fin I.F × ℕ =>
      (graphPieceRep D cert (ownerFamilyAnchor D cert hmst I p.1),
        p.2 * 2 ^ qIdx D cert (ownerFamilyAnchor D cert hmst I p.1))) hpairs
    have hraw : (allMarkersList D cert)[(I.markerOf i.1).val] =
        (allMarkersList D cert)[(I.markerOf j.1).val] := hi.trans (hcoords.trans hjs.symm)
    have hmarkers : i.1 = j.1 := I.markerOf.injective
      (Fin.ext ((List.Nodup.getElem_inj_iff (allMarkersList_nodup D cert)).mp hraw))
    rcases i with ⟨m,i⟩
    rcases j with ⟨n,j⟩
    dsimp only at hmarkers
    subst n
    have hnd : ((I.activations m).map (fun c => c.family)).Nodup := by
      simpa only [List.nodup_iff_pairwise_ne,List.pairwise_map] using hc.distinct_families m
    have hfamilies : ((I.activations m).map (fun c => c.family))[i.val] =
        ((I.activations m).map (fun c => c.family))[j.val] := by
      simpa only [List.getElem_map,cell] using hf
    have hij : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hfamilies)
    subst j
    rfl
  have hcard := Fintype.card_le_of_injective tag hinj
  simpa only [domain,codomain,Fintype.card_sigma,Fintype.card_fin] using hcard

theorem ownerActivation_total_le (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    (∑ m : Fin I.M, (I.activations m).length) ≤ 267 * G.n := by
  have hcount := ownerActivation_count_le D cert hmst I hc
  have hsum := ownerIndex_sum_families_real_le D cert hmst I
    (fun f => (familyScanCount D cert f.1 f.2 : ℝ)) (by intro f hf; positivity)
  have hbound := hsum.trans (by
    simpa only [Nat.cast_sum] using sum_familyScanCount_le D cert hmst)
  have hn : (∑ f : Fin I.F, familyScanCount D cert (I.familyID f).1 (I.familyID f).2) ≤ 267 * G.n := by
    exact_mod_cast hbound
  exact hcount.trans hn
/-- The same bound for activations traversed by the actual marker order. -/
theorem ownerActivation_ordered_total_le (I : OwnerSchedulerIndex D cert hmst)
    (hc : OwnerActivationCertificate D cert hmst I) :
    (I.markerOrder.flatMap I.activations).length ≤ 267 * G.n := by
  have hp := (I.markerOrder_perm.map (fun m => (I.activations m).length)).sum_eq
  have heq : (I.markerOrder.flatMap I.activations).length =
      ∑ m : Fin I.M, (I.activations m).length := by
    rw [List.length_flatMap,hp]
    simp only [List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  rw [heq]
  exact ownerActivation_total_le D cert hmst I hc

theorem ownerMarker_count_le (I : OwnerSchedulerIndex D cert hmst) : I.M ≤ 1056 * G.n := by
  have heq : I.M = (markerDAG D cert).k := by
    simpa only [Fintype.card_fin] using Fintype.card_congr I.markerOf
  rw [heq]
  exact allMarkersList_length_le D cert

end SSSP.Auxiliary
