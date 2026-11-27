import SSSP.Auxiliary.OwnerSchedulerFeasibility
set_option autoImplicit false
set_option maxHeartbeats 0
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

 theorem ownerIndex_rep_injective (I : OwnerSchedulerIndex D cert hmst) : Function.Injective I.rep := by
  intro a b he
  have hi := congrArg (fun v : {v : Fin (auxGraph D cert).n // v ≠ auxRoot D cert} => I.atomOfVertex v.1 v.2)
    (show (⟨I.rep a,I.rep_nonroot a⟩ : {v : Fin (auxGraph D cert).n // v ≠ auxRoot D cert}) =
      ⟨I.rep b,I.rep_nonroot b⟩ from Subtype.ext he)
  simpa only [I.rep_atom] using hi

 theorem ownerIndex_local_copy_fiber_le (I : OwnerSchedulerIndex D cert hmst)
    (a : Fin I.A) (v : Fin (auxGraph D cert).n) :
    (Finset.univ.filter (fun x : Fin (I.bundle a).cap.D.N => (I.bundle a).cap.D.proj x = v)).card ≤ 4 := by
  by_cases hx : ∃ x : Fin (I.bundle a).cap.D.N, (I.bundle a).cap.D.proj x = v
  · obtain ⟨x0,hx0⟩ := hx
    have hsub : Finset.univ.filter (fun x : Fin (I.bundle a).cap.D.N => (I.bundle a).cap.D.proj x = v) ⊆
        Finset.univ.filter (fun x => (I.bundle a).cap.localProj x = (I.bundle a).cap.localProj x0) := by
      intro x hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      apply atomVertProj_inj D cert (I.rep a)
      have hx := (Finset.mem_filter.mp hm).2
      exact ((I.bundle a).cap.proj_eq x).symm.trans (hx.trans (hx0.symm.trans ((I.bundle a).cap.proj_eq x0)))
    exact (Finset.card_le_card hsub).trans ((I.bundle a).cap.copies_per_vertex_le _)
  · have he : Finset.univ.filter (fun x : Fin (I.bundle a).cap.D.N => (I.bundle a).cap.D.proj x = v) = ∅ := by
      apply Finset.ext
      intro x
      constructor
      · intro hm
        exact False.elim (hx ⟨x,(Finset.mem_filter.mp hm).2⟩)
      · intro hm
        cases hm
    rw [he]
    exact Nat.zero_le _

abbrev OwnerCopy (I : OwnerSchedulerIndex D cert hmst) := Σ a : Fin I.A, Fin (I.bundle a).cap.D.N
noncomputable def ownerCopyProj (I : OwnerSchedulerIndex D cert hmst) (x : OwnerCopy D cert hmst I) : Fin (auxGraph D cert).n :=
  (I.bundle x.1).cap.D.proj x.2

 theorem ownerCopy_same_atom (I : OwnerSchedulerIndex D cert hmst)
    (x y : OwnerCopy D cert hmst I) (he : ownerCopyProj D cert hmst I x = ownerCopyProj D cert hmst I y) :
    x.1 = y.1 := by
  apply ownerIndex_rep_injective D cert hmst I
  have hx := atomRep_eq_of_mem D cert (ownerIndex_local_proj_mem D cert hmst I x.1 x.2)
  have hy := atomRep_eq_of_mem D cert (ownerIndex_local_proj_mem D cert hmst I y.1 y.2)
  rw [I.rep_canonical] at hx hy
  exact hx.symm.trans ((congrArg (atomRep D cert) he).trans hy)
 theorem ownerCopy_fiber_le (I : OwnerSchedulerIndex D cert hmst) (v : Fin (auxGraph D cert).n) :
    (Finset.univ.filter (fun x : OwnerCopy D cert hmst I => ownerCopyProj D cert hmst I x = v)).card ≤ 4 := by
  let big := Finset.univ.filter (fun x : OwnerCopy D cert hmst I => ownerCopyProj D cert hmst I x = v)
  by_cases hb : big.Nonempty
  · obtain ⟨⟨a0,x0⟩,hx0⟩ := hb
    let small := Finset.univ.filter (fun x : Fin (I.bundle a0).cap.D.N => (I.bundle a0).cap.D.proj x = v)
    have ha : ∀ z ∈ big, z.1 = a0 := by
      intro z hz
      exact ownerCopy_same_atom D cert hmst I z ⟨a0,x0⟩
        ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hx0).2.symm)
    have hmap : Set.MapsTo (fun z : OwnerCopy D cert hmst I => z.2.val) big (small.image Fin.val) := by
      intro z hz
      rcases z with ⟨a,x⟩
      have he := ha ⟨a,x⟩ hz
      dsimp only at he
      subst a
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩,rfl⟩
    have hinj : Set.InjOn (fun z : OwnerCopy D cert hmst I => z.2.val) big := by
      intro z hz y hy heq
      rcases z with ⟨a,x⟩
      rcases y with ⟨b,y⟩
      have h1 := ha ⟨a,x⟩ hz
      have h2 := ha ⟨b,y⟩ hy
      dsimp only at h1 h2
      subst a
      subst b
      congr 1
      exact Fin.ext heq
    exact (Finset.card_le_card_of_injOn _ hmap hinj).trans
      ((Finset.card_image_le).trans (ownerIndex_local_copy_fiber_le D cert hmst I a0 v))
  · have he : big = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
    change big.card ≤ 4
    rw [he]
    exact Nat.zero_le _

 theorem ownerCopy_weighted_sum_le (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin (auxGraph D cert).n → ℕ) :
    (∑ a : Fin I.A, ∑ x : Fin (I.bundle a).cap.D.N, weight ((I.bundle a).cap.D.proj x)) ≤
      4 * ∑ v : Fin (auxGraph D cert).n, weight v := by
  let proj := ownerCopyProj D cert hmst I
  have hcell : ∀ v, (∑ z ∈ (Finset.univ.filter (fun z : OwnerCopy D cert hmst I => proj z = v)), weight (proj z)) ≤
      4 * weight v := by
    intro v
    have he : (∑ z ∈ (Finset.univ.filter (fun z : OwnerCopy D cert hmst I => proj z = v)), weight (proj z)) =
        (Finset.univ.filter (fun z : OwnerCopy D cert hmst I => proj z = v)).card * weight v := by
      apply Finset.sum_const_nat
      intro z hz
      rw [(Finset.mem_filter.mp hz).2]
    rw [he]
    exact Nat.mul_le_mul_right _ (ownerCopy_fiber_le D cert hmst I v)
  have hs : (∑ z : OwnerCopy D cert hmst I, weight (proj z)) ≤ 4 * ∑ v, weight v := by
    rw [← Finset.sum_fiberwise Finset.univ proj (fun z => weight (proj z))]
    simpa only [← Finset.mul_sum] using Finset.sum_le_sum (fun v _ => hcell v)
  simpa only [Fintype.sum_sigma,proj,ownerCopyProj] using hs

/-- A physical adjacency can be scanned by at most four local copies over the
entire run; fresh emission budgets therefore total at most eight input edges. -/
 theorem ownerCopy_adjacency_budget_le (I : OwnerSchedulerIndex D cert hmst) :
    (∑ a : Fin I.A, ∑ x : Fin (I.bundle a).cap.D.N,
      ((auxGraph D cert).adj ((I.bundle a).cap.D.proj x)).length) ≤ 8 * G.m := by
  have hs := ownerCopy_weighted_sum_le D cert hmst I (fun v => ((auxGraph D cert).adj v).length)
  have ha := (auxGraph D cert).adj_sum_len
  have hm : (auxGraph D cert).m ≤ G.m := auxMultigraph_m_le D cert
  omega

 theorem ownerIndex_sum_atoms_le (I : OwnerSchedulerIndex D cert hmst)
    (weight : Fin (auxGraph D cert).n → ℕ) :
    (∑ a : Fin I.A, weight (I.rep a)) ≤ ∑ r ∈ atomReps D cert, weight r := by
  have hsub : Finset.univ.image I.rep ⊆ atomReps D cert := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    have hm := atomRep_mem_atomReps D cert (I.rep_nonroot a)
    simpa only [I.rep_canonical] using hm
  have hinj : Set.InjOn I.rep (Finset.univ : Finset (Fin I.A)) :=
    fun a _ b _ he => ownerIndex_rep_injective D cert hmst I he
  calc (∑ a : Fin I.A, weight (I.rep a))
      = ∑ r ∈ Finset.univ.image I.rep, weight r := (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ atomReps D cert, weight r := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

 theorem ownerIndex_A_le (I : OwnerSchedulerIndex D cert hmst) : I.A ≤ G.n := by
  have h := ownerIndex_sum_atoms_le D cert hmst I (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  exact h.trans (atomReps_card_le D cert hmst)

 theorem ownerIndex_familySizes_sum (I : OwnerSchedulerIndex D cert hmst) :
    (∑ f : Fin I.F, I.familySize f) = I.A := by
  let f : (Σ g : Fin I.F, Fin (I.familySize g)) → Fin I.A := fun z => I.familyOrder z.1 z.2
  have hi : Function.Injective f := by
    intro x y he
    rcases x with ⟨g,p⟩
    rcases y with ⟨h,q⟩
    have he' : I.familyOrder g p = I.familyOrder h q := he
    have hgh := congrArg I.familyOf he'
    rw [I.familyOf_order,I.familyOf_order] at hgh
    subst h
    have hpq := I.familyOrder_inj g he'
    subst q
    rfl
  have hs : Function.Surjective f := fun a => ⟨⟨I.familyOf a,I.familyPos a⟩,I.familyPos_spec a⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using hc

 theorem ownerIndex_F_le (I : OwnerSchedulerIndex D cert hmst) : I.F ≤ I.A := by
  have h := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (Fin I.F))) => I.familySize_pos f)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    ownerIndex_familySizes_sum D cert hmst I] using h

 theorem ownerIndex_localSizes (I : OwnerSchedulerIndex D cert hmst) :
    (∑ a : Fin I.A, (I.bundle a).cap.D.N) ≤ 4 * G.n ∧
    (∑ a : Fin I.A, (I.bundle a).cap.D.M) ≤ 8 * G.m + 2 * G.n := by
  have hn := (ownerIndex_sum_atoms_le D cert hmst I (fun r => (atomPosGraph D cert r).n)).trans
    (sum_atomPosGraph_n_le D cert hmst)
  have hm := (ownerIndex_sum_atoms_le D cert hmst I (fun r => (atomPosGraph D cert r).m)).trans
    (sum_atomPosGraph_m_le D cert)
  have hN := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin I.A))) => (I.bundle a).cap.N_le)
  have hM := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin I.A))) => (I.bundle a).cap.M_le)
  change (∑ a : Fin I.A, (I.bundle a).cap.D.N) ≤ ∑ a : Fin I.A, 4 * (atomPosGraph D cert (I.rep a)).n at hN
  change (∑ a : Fin I.A, (I.bundle a).cap.D.M) ≤ ∑ a : Fin I.A,
    (8 * (atomPosGraph D cert (I.rep a)).m + 2 * (atomPosGraph D cert (I.rep a)).n) at hM
  rw [← Finset.mul_sum] at hN
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hM
  constructor <;> omega

end SSSP.Auxiliary
