import SSSP.Routing.StoredSampleQuotientEdges
import SSSP.Routing.StoredQuotientGraph

/-! Build every quotient graph field from retained sampled weights and the
actual component/ID dictionaries. The old pair-key function is proof-only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical
noncomputable def buildStoredSampleQuotientAt (G : PivotGraph) (S : SampleGraph G.t) (a : ℝ) (ha : 0 < a)
    (uf : SmallLargeUF G.t)
    (huf_equiv : ∀ x y, uf.comp x = uf.comp y ↔
      SubReachable (S.E.filter fun e => S.w e < a / (TParam G.t : ℝ) ^ 2) x y)
    (records : List (SampledEdgeRecord G))
    (weights : ∀record∈records,record.weight=S.w s(record.source,record.target))
    (hwin_nodup : ((records.map fun record =>(record.source,record.target)).map fun p => s(p.1, p.2)).Nodup)
    (hwin_iff : ∀ e : Sym2 (Fin G.t),
      (∃ p ∈ (records.map fun record =>(record.source,record.target)), s(p.1, p.2) = e) ↔
      e ∈ S.E ∧ a / (TParam G.t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam G.t : ℝ) ^ 2 * a) :
    Comp (QuotientData S a) :=by
  let idComp := assignStoredQuotientLocalIds G uf.comp records (fun _ => none) 0
  let idRes := idComp.val
  have hid0 : QuotientLocalIdInv (fun _ : Fin G.t => (none : Option ℕ)) 0 :=
    quotientLocalIdInv_empty G.t
  have hid := assignQuotientLocalIdsReference_spec uf.comp (records.map fun record =>(record.source,record.target)) (fun _ => none) 0 hid0
  have idValue := assignStoredQuotientLocalIds_reference G uf.comp records (fun _ =>none) 0
  change idRes=_ at idValue
  rw [←idValue] at hid
  let mapComp := mapStoredQuotientEdges G uf.comp idRes.1 (quotientLocalIdInv_lt_next hid.1) records
  let qEdges := mapComp.val
  have hmap := mapQuotientEdgesReference_spec S.w uf.comp idRes.1 (quotientLocalIdInv_lt_next hid.1) (records.map fun record =>(record.source,record.target)) hid.2.2.1
  have mapValue := mapStoredQuotientEdges_reference G uf.comp idRes.1 (quotientLocalIdInv_lt_next hid.1) S.w records weights
  change qEdges=_ at mapValue
  rw [←mapValue] at hmap
  have hnn : ∀ e ∈ qEdges, 0 ≤ e.2.2 := by
    intro e he
    obtain ⟨p, hp, _, _, _, hw⟩ := hmap.2.2.1 e he
    rw [hw]
    exact S.w_nonneg ((hwin_iff s(p.1, p.2)).mp ⟨p, hp, rfl⟩).1
  let mgComp := buildStoredQuotientGraph idRes.2 qEdges hnn
  let Q := mgComp.val
  have hQn : Q.n = idRes.2 := rfl
  have hQm : Q.m=qEdges.length := buildStoredQuotientGraph_m idRes.2 qEdges hnn
  have hQu (e : Fin Q.m) : Q.u e=(qEdges[e.val]'(by rw [←hQm];exact e.isLt)).1 :=
    buildStoredQuotientGraph_u idRes.2 qEdges hnn e
  have hQv (e : Fin Q.m) : Q.v e=(qEdges[e.val]'(by rw [←hQm];exact e.isLt)).2.1 :=
    buildStoredQuotientGraph_v idRes.2 qEdges hnn e
  have hQw (e : Fin Q.m) : Q.w e=(qEdges[e.val]'(by rw [←hQm];exact e.isLt)).2.2 :=
    buildStoredQuotientGraph_w idRes.2 qEdges hnn e
  let toFin : (k : ℕ) → k < idRes.2 → Fin Q.n := fun k hk => ⟨k, hQn.symm ▸ hk⟩
  let compMap : Fin G.t → Option (Fin Q.n) := fun x =>
    (idRes.1 (uf.comp x)).attach.map fun ⟨k, hk⟩ => toFin k ((quotientLocalIdInv_lt_next hid.1) _ k hk)
  have hcompMap_none : ∀ x, idRes.1 (uf.comp x) = none → compMap x = none := by
    intro x hx; simp [compMap, hx]
  have hcompMap_some : ∀ x k (hk : idRes.1 (uf.comp x) = some k),
      compMap x = some (toFin k ((quotientLocalIdInv_lt_next hid.1) _ k hk)) := by
    intro x k hk; simp [compMap, hk]
  exact Comp.bind idComp fun _ =>
  Comp.bind mapComp fun _ =>
  Comp.bind mgComp fun _ =>
  Comp.pure
    { Q := Q
      v_le_t := by
        rw [hQn, quotientLocalIdInv_card_eq hid.1]
        calc (Finset.univ.filter fun c : Fin G.t => (idRes.1 c).isSome).card
            ≤ (Finset.univ : Finset (Fin G.t)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = G.t := by simp
      v_le_two_m := by
        rw [hQn,hQm]
        rw [hmap.1]
        have h1 : idRes.2 ≤ 0 + 2 * ((records.map fun record =>(record.source,record.target)).filter fun p => decide (uf.comp p.1 ≠ uf.comp p.2)).length :=
          hid.2.2.2.1
        omega
      compMap := compMap
      compMap_congr := fun x y hr => by
        have hceq : uf.comp x = uf.comp y := (huf_equiv x y).mpr hr
        cases hcx : idRes.1 (uf.comp x) with
        | none =>
          rw [hcompMap_none x hcx, hcompMap_none y (by rw [← hceq, hcx])]
        | some k =>
          have hcy : idRes.1 (uf.comp y) = some k := by rw [← hceq, hcx]
          rw [hcompMap_some x k hcx, hcompMap_some y k hcy]
      compMap_eq_iff := fun x y x' y' hx' hy' => by
        cases hcx : idRes.1 (uf.comp x) with
        | none => rw [hcompMap_none x hcx] at hx'; cases hx'
        | some kx =>
          cases hcy : idRes.1 (uf.comp y) with
          | none => rw [hcompMap_none y hcy] at hy'; cases hy'
          | some ky =>
            rw [hcompMap_some x kx hcx] at hx'
            rw [hcompMap_some y ky hcy] at hy'
            have hx'' := Option.some.inj hx'
            have hy'' := Option.some.inj hy'
            subst hx''; subst hy''
            rw [← huf_equiv x y]
            constructor
            · intro hfin
              have hk : kx = ky := congrArg Fin.val hfin
              subst hk
              exact (quotientLocalIdInv_inj hid.1) _ _ kx hcx hcy
            · intro hceq
              rw [hceq] at hcx
              have hk : kx = ky := Option.some.inj (hcx.symm.trans hcy)
              ext; exact hk
      edge_of_sample := fun u v huvE hge hle hnr => by
        obtain ⟨p, hp, hpeq⟩ := (hwin_iff s(u, v)).mpr ⟨huvE, hge, hle⟩
        have hcomp_ne : uf.comp p.1 ≠ uf.comp p.2 := by
          intro hceq
          have hreach := (huf_equiv p.1 p.2).mp hceq
          rw [Sym2.eq_iff] at hpeq
          rcases hpeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnr hreach
          · exact hnr (subReachable_symm hreach)
        obtain ⟨k1, k2, hk1, hk2, hmem⟩ := hmap.2.1 p hp hcomp_ne
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
        let e : Fin Q.m := ⟨idx, by rw [hQm];exact hidx_lt⟩
        have hue : Q.u e = toFin k1 ((quotientLocalIdInv_lt_next hid.1) _ k1 hk1) := by
          rw [hQu e]
          change (qEdges[idx]'hidx_lt).1=toFin k1 ((quotientLocalIdInv_lt_next hid.1) _ k1 hk1)
          rw [hidx_eq]
        have hve : Q.v e = toFin k2 ((quotientLocalIdInv_lt_next hid.1) _ k2 hk2) := by
          rw [hQv e]
          change (qEdges[idx]'hidx_lt).2.1=toFin k2 ((quotientLocalIdInv_lt_next hid.1) _ k2 hk2)
          rw [hidx_eq]
        have hwe : Q.w e = S.w s(p.1, p.2) := by
          rw [hQw e]
          change (qEdges[idx]'hidx_lt).2.2 = _
          rw [hidx_eq]
        rw [hpeq] at hwe
        rw [Sym2.eq_iff] at hpeq
        rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨toFin k1 ((quotientLocalIdInv_lt_next hid.1) _ k1 hk1), toFin k2 ((quotientLocalIdInv_lt_next hid.1) _ k2 hk2), e,
            ?_, ?_, Or.inl ⟨hue, hve⟩, hwe⟩
          · rw [← h1]; exact hcompMap_some p.1 k1 hk1
          · rw [← h2]; exact hcompMap_some p.2 k2 hk2
        · refine ⟨toFin k2 ((quotientLocalIdInv_lt_next hid.1) _ k2 hk2), toFin k1 ((quotientLocalIdInv_lt_next hid.1) _ k1 hk1), e,
            ?_, ?_, Or.inr ⟨hue, hve⟩, hwe⟩
          · rw [← h2]; exact hcompMap_some p.2 k2 hk2
          · rw [← h1]; exact hcompMap_some p.1 k1 hk1
      sample_of_edge := fun e => by
        have hmem : qEdges[e.val]'(by rw [←hQm];exact e.isLt) ∈ qEdges := List.getElem_mem (by rw [←hQm];exact e.isLt)
        obtain ⟨p, hp, _, hk1, hk2, hw⟩ := hmap.2.2.1 _ hmem
        obtain ⟨hpE, hpge, hple⟩ := (hwin_iff s(p.1, p.2)).mp ⟨p, hp, rfl⟩
        refine ⟨p.1, p.2, hpE, hpge, hple, ?_, ?_, (hQw e).trans hw⟩
        · rw [hcompMap_some p.1 _ hk1,hQu e]; rfl
        · rw [hcompMap_some p.2 _ hk2,hQv e]; rfl
      m_le_window := by
        rw [hQm]
        rw [hmap.1]
        have hsub : ((records.map fun record =>(record.source,record.target)).map fun p => s(p.1, p.2)).toFinset ⊆
            S.E.filter (fun e => a / (TParam G.t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam G.t : ℝ) ^ 2 * a) := by
          intro e he
          simp only [List.mem_toFinset] at he
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
          have h := (hwin_iff s(p.1, p.2)).mp ⟨p, hp, rfl⟩
          exact Finset.mem_filter.mpr ⟨h.1, h.2⟩
        calc ((records.map fun record =>(record.source,record.target)).filter fun p => decide (uf.comp p.1 ≠ uf.comp p.2)).length
            ≤ (records.map fun record =>(record.source,record.target)).length := List.length_filter_le _ _
          _ = ((records.map fun record =>(record.source,record.target)).map fun p => s(p.1, p.2)).length := (List.length_map _).symm
          _ = ((records.map fun record =>(record.source,record.target)).map fun p => s(p.1, p.2)).toFinset.card :=
              (List.toFinset_card_of_nodup hwin_nodup).symm
          _ ≤ (S.E.filter fun e => a / (TParam G.t : ℝ) ^ 2 ≤ S.w e ∧ S.w e ≤ (TParam G.t : ℝ) ^ 2 * a).card :=
              Finset.card_le_card hsub }

end SSSP.Routing
