import SSSP.Auxiliary.OwnerActivationConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem buildOwnerActivations_mem (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (m : Fin I.M) (cell : OwnerFamilyActivation I.F) :
    cell ∈ (buildOwnerActivations D cert hmst I A).val m ↔
      ∃ f, (m,cell) ∈ ownerFamilyActivationRecords D cert hmst I A f := by
  rw [buildOwnerActivations_val]
  constructor
  · intro h
    obtain ⟨⟨n,c⟩,hrec,heq⟩ := List.mem_map.mp h
    have hn : n = m := of_decide_eq_true (List.mem_filter.mp hrec).2
    have hc : c = cell := heq
    subst n
    subst c
    obtain ⟨f,hf,hrec⟩ := List.mem_flatMap.mp (List.mem_filter.mp hrec).1
    exact ⟨f,hrec⟩
  · rintro ⟨f,hrec⟩
    apply List.mem_map.mpr
    refine ⟨(m,cell),?_,rfl⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨f,List.mem_finRange f,hrec⟩,by simp⟩

theorem buildOwnerActivations_width (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (m : Fin I.M) (cell : OwnerFamilyActivation I.F)
    (h : cell ∈ (buildOwnerActivations D cert hmst I A).val m) :
    cell.right = cell.left + I.width cell.family := by
  obtain ⟨f,hrec⟩ := (buildOwnerActivations_mem D cert hmst I A m cell).mp h
  obtain ⟨hm,hd,hf,hl,hr⟩ := (ownerFamilyActivationRecords_mem D cert hmst I A f m cell).mp hrec
  rw [hr,hl,hf,A.width_eq]

noncomputable def ownerIndexWithBuiltActivations (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) : OwnerSchedulerIndex D cert hmst :=
  {I with activations := (buildOwnerActivations D cert hmst I A).val
          activation_width := buildOwnerActivations_width D cert hmst I A}

theorem ownerFamilyMarker_unique (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (j : ℕ) (m n : Fin I.M)
    (hm : OwnerFamilyMarker D cert hmst I f j m) (hn : OwnerFamilyMarker D cert hmst I f j n) : m = n := by
  have he := (List.Nodup.getElem_inj_iff (allMarkersList_nodup D cert)).mp (hm.trans hn.symm)
  exact I.markerOf.injective (Fin.ext he)

theorem buildOwnerActivations_canonical_iff (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (m : Fin I.M) (cell : OwnerFamilyActivation I.F) :
    cell ∈ (buildOwnerActivations D cert hmst I A).val m ↔ OwnerCanonicalActivation D cert hmst I m cell := by
  rw [buildOwnerActivations_mem]
  constructor
  · rintro ⟨f,hrec⟩
    obtain ⟨hm,hd,hf,hl,hr⟩ := (ownerFamilyActivationRecords_mem D cert hmst I A f m cell).mp hrec
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
    have hraw := A.marker_at f ⟨j,hj⟩
    have hstart := A.start_at f ⟨j,hj⟩
    rw [he] at hraw hstart
    refine ⟨j,?_,(by rw [hf]; exact hl.trans hstart),?_,?_,?_⟩
    · rw [hf,← A.length_eq]
      exact hj
    · rw [hr,hl,hf,A.width_eq]
    · rw [hl,hf,← A.horizon_eq]
      exact hd
    · rwa [hf]
  · rintro ⟨j,hj,hl,hr,hh,hraw⟩
    let f := cell.family
    have hjlen : j < (A.cells f).length := by rw [A.length_eq]; exact hj
    have hraw' := A.marker_at f ⟨j,hjlen⟩
    have he : (A.cells f)[j] = m := ownerFamilyMarker_unique D cert hmst I f j _ m hraw' hraw
    have hm : m ∈ A.cells f := he ▸ List.getElem_mem hjlen
    have ht := A.start_at f ⟨j,hjlen⟩
    rw [he] at ht
    have hl' : cell.left = A.start m := hl.trans ht.symm
    refine ⟨f,(ownerFamilyActivationRecords_mem D cert hmst I A f m cell).mpr ⟨hm,?_,rfl,hl',?_⟩⟩
    · rw [A.horizon_eq,← hl']
      exact hh
    · rw [hr,hl',A.width_eq]
theorem ownerActivationRecords_tags_nodup (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) :
    (((List.finRange I.F).flatMap (ownerFamilyActivationRecords D cert hmst I A)).map
      (fun r => (r.1,r.2.family))).Nodup := by
  have he : (((List.finRange I.F).flatMap (ownerFamilyActivationRecords D cert hmst I A)).map
      (fun r => (r.1,r.2.family))) =
      (List.finRange I.F).flatMap (fun f =>
        ((A.cells f).takeWhile (fun m => decide (A.start m ≤ A.horizon f))).map (fun m => (m,f))) := by
    simp only [List.map_flatMap,ownerFamilyActivationRecords,List.map_map,Function.comp_def]
  rw [he,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro f hf
    exact ((A.nodup D cert hmst I f).sublist (List.takeWhile_sublist _)).map (fun _ _ h => congrArg Prod.fst h)
  · exact (List.nodup_finRange I.F).imp_of_mem fun {f g} hf hg hne => by
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp hq
      obtain ⟨m,hm,he⟩ := List.mem_map.mp hp
      obtain ⟨n,hn,he'⟩ := List.mem_map.mp hq
      have hfg := congrArg Prod.snd (he.trans he'.symm)
      exact hne hfg

theorem buildOwnerActivations_distinct_families (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (m : Fin I.M) :
    ((buildOwnerActivations D cert hmst I A).val m).Pairwise (fun c d => c.family ≠ d.family) := by
  rw [buildOwnerActivations_val,List.pairwise_map]
  have hp : ((List.finRange I.F).flatMap (ownerFamilyActivationRecords D cert hmst I A)).Pairwise
      (fun r s => (r.1,r.2.family) ≠ (s.1,s.2.family)) := by
    simpa only [List.nodup_iff_pairwise_ne,List.pairwise_map] using ownerActivationRecords_tags_nodup D cert hmst I A
  exact (hp.filter (fun r => decide (r.1 = m))).imp_of_mem fun {r s} hr hs hne hf => by
    have hm1 : r.1 = m := of_decide_eq_true (List.mem_filter.mp hr).2
    have hm2 : s.1 = m := of_decide_eq_true (List.mem_filter.mp hs).2
    exact hne (Prod.ext (hm1.trans hm2.symm) hf)

/-- The actual horizon scan and bucket writes construct all three static
activation certificates consumed by the complete scheduler proof. -/
theorem ownerIndexWithBuiltActivations_certificate (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) :
    OwnerActivationCertificate D cert hmst (ownerIndexWithBuiltActivations D cert hmst I A) := by
  constructor
  · intro m cell
    change cell ∈ (buildOwnerActivations D cert hmst I A).val m ↔ OwnerCanonicalActivation D cert hmst I m cell
    exact buildOwnerActivations_canonical_iff D cert hmst I A m cell
  · intro m
    exact buildOwnerActivations_distinct_families D cert hmst I A m
  · intro f j hj
    change Fin I.F at f
    change j < ownerFamilyCalendarCount D cert hmst I f at hj
    change ∃ m, OwnerFamilyMarker D cert hmst I f j m
    have hlen : j < (A.cells f).length := by rw [A.length_eq]; exact hj
    exact ⟨(A.cells f)[j],A.marker_at f ⟨j,hlen⟩⟩

end SSSP.Auxiliary
