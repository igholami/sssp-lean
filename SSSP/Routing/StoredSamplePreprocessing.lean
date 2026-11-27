import SSSP.Routing.StoredSampleSort
import SSSP.Routing.StoredSampleBandScan
import SSSP.Routing.StoredSampleMergeForest
import SSSP.Routing.StoredSampleQuotientSweepRefinement
import SSSP.Primitives.TreeQueries

/-! Actual retained-record preprocessing for Algorithm 5. Every stage consumes
returned arrays; pair weights and reference algorithms occur only in proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

structure StoredSamplePreData {t : ℕ} (S : SampleGraph t) where
  anchors : List ℝ
  anchors_len_le : anchors.length ≤ S.E.card
  anchors_pos : ∀ a ∈ anchors, 0 < a
  anchors_step : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1]
  mf : MergeForestData t
  tqMf : TreeQueryIndex mf.forest
  qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]
  sameComp_iff : ∀ x y : Fin t,
    mf.forest.sameComponent ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ ↔
    SubReachable S.E x y
  conn_info : ∀ (x y : Fin t), x ≠ y → SubReachable S.E x y →
    ∃ (m : Fin (2 * t)) (hb : mf.mergeBand m < anchors.length)
      (x' y' : Fin (qds ⟨mf.mergeBand m, hb⟩).Q.n) (d dS : ℝ),
      mf.forest.lca ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ = some m ∧
      (qds ⟨mf.mergeBand m, hb⟩).compMap x = some x' ∧
      (qds ⟨mf.mergeBand m, hb⟩).compMap y = some y' ∧
      x' ≠ y' ∧
      (qds ⟨mf.mergeBand m, hb⟩).Q.Reachable x' y' ∧
      (qds ⟨mf.mergeBand m, hb⟩).Q.dist x' y' = (d : WithTop ℝ) ∧
      dSub S.E S.w x y = (dS : WithTop ℝ) ∧
      anchors[mf.mergeBand m]'hb ≤ d ∧ d ≤ dS ∧
      dS ≤ d + anchors[mf.mergeBand m]'hb
  sum_q : (∑ b : Fin anchors.length, ((qds b).Q.n + (qds b).Q.m)) ≤ 15 * S.E.card
  sum_v : (∑ b : Fin anchors.length, (qds b).Q.n) ≤ 10 * S.E.card

theorem storedSamplePre_sum_v {t : ℕ} (ht : 2 ≤ t) (S : SampleGraph t)
    (anchors : List ℝ) (hpos : ∀ a ∈ anchors, 0 < a)
    (hstep : ∀ i (hi : i + 1 < anchors.length), (TParam t : ℝ) * anchors[i] ≤ anchors[i + 1])
    (qds : ∀ b : Fin anchors.length, QuotientData S anchors[b.val]) :
    (∑ b : Fin anchors.length, (qds b).Q.n) ≤ 10 * S.E.card := by
  have hsum_m : (∑ b : Fin anchors.length, (qds b).Q.m) ≤ 5 * S.E.card := by
    have hT2 : (2 : ℝ) ≤ (TParam t : ℝ) := by
      have := TParam_ge (t := t); exact_mod_cast (show 2 ≤ TParam t by omega)
    calc ∑ b : Fin anchors.length, (qds b).Q.m
        ≤ ∑ b : Fin anchors.length,
            (S.E.filter fun e => anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
              S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val]).card :=
          Finset.sum_le_sum fun b _ => (qds b).m_le_window
      _ = ∑ b : Fin anchors.length, ∑ e ∈ S.E,
            if anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val] then 1 else 0 :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e ∈ S.E, ∑ b : Fin anchors.length,
            if anchors[b.val] / (TParam t : ℝ) ^ 2 ≤ S.w e ∧
               S.w e ≤ (TParam t : ℝ) ^ 2 * anchors[b.val] then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ S.E, 5 := Finset.sum_le_sum fun e he => by
          rw [Finset.sum_boole, Nat.cast_id]
          exact card_bands_containing_weight_le_five hT2 (S.w_pos e he) hpos hstep
      _ = 5 * S.E.card := by simp [mul_comm]
  calc ∑ b : Fin anchors.length, (qds b).Q.n
      ≤ ∑ b : Fin anchors.length, 2 * (qds b).Q.m :=
        Finset.sum_le_sum fun b _ => (qds b).v_le_two_m
    _ = 2 * ∑ b : Fin anchors.length, (qds b).Q.m := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (5 * S.E.card) := Nat.mul_le_mul_left 2 hsum_m
    _ = 10 * S.E.card := by ring

noncomputable def buildStoredSamplePreprocessing (G : PivotGraph) (ht : 2≤G.t) (S : SampleGraph G.t)
    (records : List (SampledEdgeRecord G))
    (input_perm : (records.map fun r =>(r.source,r.target)).Perm S.edgeList)
    (input_weights : ∀r∈records,r.weight=S.w s(r.source,r.target)) : Comp (StoredSamplePreData S) := by
  let sortComp :=sortStoredSampleRecords G records
  let sorted :=sortComp.val
  have sorted_weights : ∀r∈sorted,r.weight=S.w s(r.source,r.target) :=
    fun r member =>input_weights r ((sortStoredSampleRecords_perm G records).subset member)
  have hperm_s : (sorted.map fun r =>(r.source,r.target)).Perm S.edgeList :=
    ((sortStoredSampleRecords_perm G records).map (fun r =>(r.source,r.target))).trans input_perm
  have hsort_s : (sorted.map fun r =>(r.source,r.target)).Pairwise
      (fun a b =>S.w s(a.1,a.2)≤S.w s(b.1,b.2)) := by
    rw [List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have h :=List.pairwise_iff_getElem.mp (sortStoredSampleRecords_sorted G records) i j hi hj hij
    change S.w s((sorted[i]).source,(sorted[i]).target)≤S.w s((sorted[j]).source,(sorted[j]).target)
    rw [←sorted_weights _ (List.getElem_mem hi),←sorted_weights _ (List.getElem_mem hj)]
    exact h
  let bandComp :=partitionStoredSampleBands G sorted
  let bandRes :=bandComp.val.projection
  let anchors :=bandComp.val.anchors
  have hband :=partitionBands_spec ht S (sorted.map fun r =>(r.source,r.target)) hperm_s hsort_s
  simp only [←partitionStoredSampleBands_reference G S sorted sorted_weights] at hband
  have hperm_a : (bandRes.assigned.map Prod.snd).Perm S.edgeList :=by
    rw [hband.2.1];exact hperm_s
  have hsort_a : bandRes.assigned.Pairwise
      (fun a b =>S.w s(a.2.1,a.2.2)≤S.w s(b.2.1,b.2.2)) :=by
    have h :=hsort_s
    rw [←hband.2.1,List.pairwise_map] at h
    exact h
  have assigned_weights : ∀item∈bandComp.val.assigned,item.2.weight=S.w s(item.2.source,item.2.target) :=by
    intro item member
    have h : item.2∈bandComp.val.assigned.map Prod.snd :=List.mem_map.mpr ⟨item,member,rfl⟩
    rw [partitionStoredSampleBands_records] at h
    exact sorted_weights _ h
  let mfComp :=buildStoredSampleMergeForest G S bandComp.val.assigned assigned_weights hperm_a hsort_a
  let mf :=mfComp.val.data
  have hmf :=buildMergeForest_spec S bandRes.assigned hperm_a hsort_a
  have mf_value : mf=(buildMergeForest S bandRes.assigned hperm_a hsort_a).val :=mfComp.val.data_eq
  rw [←mf_value] at hmf
  let tqMfComp :=buildTreeQueries mf.forest
  let tqMf :=tqMfComp.val
  have forest_order : (mfComp.val.selected.map fun r =>(r.source,r.target)).Pairwise
      (fun a b =>S.w s(a.1,a.2)≤S.w s(b.1,b.2)) :=by
    rw [mfComp.val.selected_pairs];exact hmf.2.2.2.1
  have forest_light : ∀(W : ℝ)(x y : Fin G.t),SubReachable (S.E.filter fun e =>S.w e<W) x y ↔
      SubReachable (((mfComp.val.selected.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).toFinset.filter fun e =>S.w e<W) x y :=by
    rw [mfComp.val.selected_pairs]
    exact hmf.2.2.2.2.2.1
  let qdsComp :=buildAllStoredQuotients G ht S sorted sorted_weights hperm_s hsort_s
    anchors hband.2.2.1 hband.2.2.2.1 mfComp.val.selected mfComp.val.selected_weights forest_order forest_light
  let qds :=qdsComp.val
  have hconn : ∀ (x y : Fin G.t), x ≠ y → SubReachable S.E x y →
      ∃ (m : Fin (2 * G.t)) (hb : mf.mergeBand m < bandRes.anchors.length)
        (x' y' : Fin (qds ⟨mf.mergeBand m, hb⟩).Q.n) (d dS : ℝ),
        mf.forest.lca ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ = some m ∧
        (qds ⟨mf.mergeBand m, hb⟩).compMap x = some x' ∧
        (qds ⟨mf.mergeBand m, hb⟩).compMap y = some y' ∧
        x' ≠ y' ∧
        (qds ⟨mf.mergeBand m, hb⟩).Q.Reachable x' y' ∧
        (qds ⟨mf.mergeBand m, hb⟩).Q.dist x' y' = (d : WithTop ℝ) ∧
        dSub S.E S.w x y = (dS : WithTop ℝ) ∧
        bandRes.anchors[mf.mergeBand m]'hb ≤ d ∧ d ≤ dS ∧
        dS ≤ d + bandRes.anchors[mf.mergeBand m]'hb := by
    intro x y hxy hreach
    have hsame : mf.forest.sameComponent ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ :=
      (hmf.1 x y).mpr hreach
    have hne_none : mf.forest.lca ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ ≠ none := by
      rw [ne_eq, mf.forest.lca_eq_none_iff]; exact not_not.mpr hsame
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne_none
    obtain ⟨_, _, hle_β, hnot_lt_β, q, hq_mem, hq_band, hq_w⟩ := hmf.2.1 x y m hxy hm
    obtain ⟨hb0, ha_lo, ha_hi⟩ := hband.2.2.2.2.1 q hq_mem
    have hb : mf.mergeBand m < bandRes.anchors.length := hq_band ▸ hb0
    have hanc_eq : bandRes.anchors[q.1]'hb0 = bandRes.anchors[mf.mergeBand m]'hb := by congr 1
    rw [hanc_eq, hq_w] at ha_lo ha_hi
    have ha_pos : 0 < bandRes.anchors[mf.mergeBand m]'hb := hband.2.2.1 _ (List.getElem_mem hb)
    obtain ⟨x', y', d, dS, hcx, hcy, hxy', hqr, hqd, hdS, haβ, hβd, hddS, hdS_le⟩ :=
      lem_quotlift ht S hxy ha_pos ha_lo ha_hi hle_β hnot_lt_β (qds ⟨mf.mergeBand m, hb⟩)
    exact ⟨m, hb, x', y', d, dS, hm, hcx, hcy, hxy', hqr, hqd, hdS, haβ.trans hβd, hddS, hdS_le⟩
  exact ⟨
      { anchors := anchors
        anchors_len_le := hband.1
        anchors_pos := hband.2.2.1
        anchors_step := hband.2.2.2.1
        mf := mf
        tqMf := tqMf
        qds := qds
        sameComp_iff := hmf.1
        conn_info := hconn
        sum_q := sum_quotient_sizes_le ht S bandRes.anchors hband.2.2.1 hband.2.2.2.1 qds
        sum_v := storedSamplePre_sum_v ht S bandRes.anchors hband.2.2.1 hband.2.2.2.1 qds },
      sortComp.trace++bandComp.trace++mfComp.trace++tqMfComp.trace++qdsComp.trace⟩

end SSSP.Routing
