import SSSP.Local.OwnerPivotConstruction
import SSSP.Outer.TreeParentEdges
import SSSP.Primitives.ParentOrder

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

noncomputable def betterCorridorEdge (G : Multigraph) (e f : Fin G.m) : Fin G.m :=
  if G.w e < G.w f then f else if G.w f < G.w e then e
  else if e.val ≤ f.val then e else f

noncomputable def chooseCorridorEdge (G : Multigraph) (e f : Fin G.m) : Comp (Fin G.m) :=
  Comp.bind (Comp.emit .arrayRead (G.w e)) fun we =>
    Comp.bind (Comp.emit .arrayRead (G.w f)) fun wf =>
      Comp.bind (Comp.emit .realCompare (decide (we < wf))) fun first =>
        Comp.bind (Comp.emit .branch first) fun takeFirst =>
          if takeFirst then Comp.pure f else
            Comp.bind (Comp.emit .realCompare (decide (wf < we))) fun second =>
              Comp.bind (Comp.emit .branch second) fun takeSecond =>
                if takeSecond then Comp.pure e else
                  Comp.bind (Comp.emit .wordCmp (decide (e.val ≤ f.val))) fun tie =>
                    Comp.bind (Comp.emit .branch tie) fun takeTie =>
                      Comp.pure (if takeTie then e else f)

@[simp] theorem chooseCorridorEdge_val (G : Multigraph) (e f : Fin G.m) :
    (chooseCorridorEdge G e f).val = betterCorridorEdge G e f := by
  by_cases h1 : G.w e < G.w f <;> by_cases h2 : G.w f < G.w e <;>
    by_cases h3 : e.val ≤ f.val <;>
    simp [chooseCorridorEdge,betterCorridorEdge,h1,h2,h3,Comp.bind_val',Comp.emit_val,Comp.pure_val]

theorem chooseCorridorEdge_cost (G : Multigraph) (e f : Fin G.m) :
    (chooseCorridorEdge G e f).cost ≤ 8 := by
  by_cases h1 : G.w e < G.w f <;> by_cases h2 : G.w f < G.w e <;>
    by_cases h3 : e.val ≤ f.val <;>
    simp [chooseCorridorEdge,h1,h2,h3,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

theorem betterCorridorEdge_spec (G : Multigraph) (e f : Fin G.m) :
    let chosen := betterCorridorEdge G e f
    (chosen = e ∨ chosen = f) ∧ G.w e ≤ G.w chosen ∧ G.w f ≤ G.w chosen ∧
      (G.w e = G.w chosen → chosen.val ≤ e.val) ∧
      (G.w f = G.w chosen → chosen.val ≤ f.val) := by
  dsimp only
  unfold betterCorridorEdge
  split_ifs with h1 h2 h3
  · refine ⟨Or.inr rfl,h1.le,le_rfl,?_,fun _ => le_rfl⟩
    intro he
    exact False.elim (ne_of_lt h1 he)
  · refine ⟨Or.inl rfl,le_rfl,h2.le,fun _ => le_rfl,?_⟩
    intro he
    exact False.elim (ne_of_lt h2 he)
  · have heq : G.w e = G.w f := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
    exact ⟨Or.inl rfl,le_rfl,heq.ge,fun _ => le_rfl,fun _ => h3⟩
  · have heq : G.w e = G.w f := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
    exact ⟨Or.inr rfl,heq.le,le_rfl,fun _ => (Nat.le_of_not_ge h3),fun _ => le_rfl⟩

noncomputable def scanCorridorMaximum (G : Multigraph) :
    List (Fin G.m) → Comp (Option (Fin G.m))
  | [] => Comp.pure none
  | e :: es => Comp.bind (scanCorridorMaximum G es) fun tail =>
      Comp.bind (Comp.emit .branch tail) fun candidate =>
        match candidate with
        | none => Comp.pure (some e)
        | some f => Comp.bind (chooseCorridorEdge G e f) fun chosen => Comp.pure (some chosen)

@[simp] theorem scanCorridorMaximum_step (G : Multigraph) (e : Fin G.m) (es : List (Fin G.m)) :
    (scanCorridorMaximum G (e :: es)).val =
      match (scanCorridorMaximum G es).val with
      | none => some e
      | some f => some (betterCorridorEdge G e f) := by
  simp only [scanCorridorMaximum,Comp.bind_val',Comp.emit_val,chooseCorridorEdge_val]
  cases (scanCorridorMaximum G es).val <;> simp [Comp.bind_val',Comp.pure_val]

theorem scanCorridorMaximum_none (G : Multigraph) (es : List (Fin G.m)) :
    (scanCorridorMaximum G es).val = none ↔ es = [] := by
  cases es with
  | nil => simp [scanCorridorMaximum]
  | cons e es => rw [scanCorridorMaximum_step]; cases (scanCorridorMaximum G es).val <;> simp

theorem scanCorridorMaximum_cost (G : Multigraph) (es : List (Fin G.m)) :
    (scanCorridorMaximum G es).cost ≤ 9 * es.length := by
  induction es with
  | nil => simp [scanCorridorMaximum]
  | cons e es ih =>
    simp only [scanCorridorMaximum,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases h : (scanCorridorMaximum G es).val with
    | none => simp only [Comp.pure_cost,List.length_cons]; omega
    | some f =>
      have hc := chooseCorridorEdge_cost G e f
      simp only [Comp.bind_cost',Comp.pure_cost,List.length_cons]
      omega

theorem scanCorridorMaximum_spec (G : Multigraph) (es : List (Fin G.m))
    (chosen : Fin G.m) (hc : (scanCorridorMaximum G es).val = some chosen) :
    chosen ∈ es ∧ (∀ e ∈ es, G.w e ≤ G.w chosen) ∧
      ∀ e ∈ es, G.w e = G.w chosen → chosen.val ≤ e.val := by
  induction es generalizing chosen with
  | nil => simp [scanCorridorMaximum] at hc
  | cons e es ih =>
    rw [scanCorridorMaximum_step] at hc
    cases ht : (scanCorridorMaximum G es).val with
    | none =>
      rw [ht] at hc
      have heq := Option.some.inj hc
      subst chosen
      have hempty := (scanCorridorMaximum_none G es).mp ht
      subst es
      simp
    | some f =>
      rw [ht] at hc
      have hchosen := Option.some.inj hc
      subst chosen
      obtain ⟨hfmem,hfbound,hftie⟩ := ih f ht
      obtain ⟨hmem,hebound,hfbound',hetie,hftie'⟩ := betterCorridorEdge_spec G e f
      refine ⟨?_,?_,?_⟩
      · rcases hmem with he | hf
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons.mpr (Or.inr (by simpa only [hf] using hfmem))
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hebound
        · exact (hfbound g hg).trans hfbound'
      · intro g hg hweight
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hetie hweight
        · have hfEq : G.w f = G.w (betterCorridorEdge G e f) := by
            apply le_antisymm hfbound'
            rw [← hweight]
            exact hfbound g hg
          exact (hftie' hfEq).trans (hftie g hg (hweight.trans hfEq.symm))

theorem scanCorridorMaximum_canonical (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (p q : Fin G.n) (hne : p ≠ q) :
    (scanCorridorMaximum G.toMultigraph (treePath T p q).edgeList).val =
      some (corridorCutEdge G T p q hne) := by
  cases hs : (scanCorridorMaximum G.toMultigraph (treePath T p q).edgeList).val with
  | none =>
    have hempty := (scanCorridorMaximum_none _ _).mp hs
    have hc := corridorCutEdge_spec G T p q hne
    have := hc.1
    rw [hempty] at this
    contradiction
  | some chosen =>
    obtain ⟨hmem,hbound,htie⟩ := scanCorridorMaximum_spec _ _ chosen hs
    have hc := corridorCutEdge_spec G T p q hne
    have hw : G.w chosen = b_T T p q := by
      apply le_antisymm (walk_w_le_maxEdge_of_mem_edgeList (treePath T p q) hmem)
      change b_T T p q ≤ G.w chosen
      rw [← hc.2.2.1]
      exact hbound _ hc.1
    have hidx : chosen.val = (corridorCutEdge G T p q hne).val := by
      apply Nat.le_antisymm
      · exact htie _ hc.1 (hc.2.2.1.trans hw.symm)
      · exact hc.2.2.2 chosen hmem hw
    exact congrArg some (Fin.ext hidx)

noncomputable def extendCorridorMaximum (G : Multigraph) (edge previous : Option (Fin G.m)) :
    Comp (Option (Fin G.m)) :=
  Comp.bind (Comp.emit .branch edge) fun next =>
    match next with
    | none => Comp.pure previous
    | some e => Comp.bind (Comp.emit .branch previous) fun old =>
        match old with
        | none => Comp.pure (some e)
        | some f => Comp.bind (chooseCorridorEdge G e f) fun chosen => Comp.pure (some chosen)

theorem extendCorridorMaximum_cost (G : Multigraph) (edge previous : Option (Fin G.m)) :
    (extendCorridorMaximum G edge previous).cost ≤ 10 := by
  cases edge with
  | none => simp [extendCorridorMaximum]
  | some e =>
    cases previous with
    | none => simp [extendCorridorMaximum]
    | some f =>
      have h := chooseCorridorEdge_cost G e f
      simp only [extendCorridorMaximum,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        Comp.pure_cost]
      omega

structure CorridorSweepState (n m : ℕ) where
  nearest : Fin n → Fin n
  maximum : Fin n → Option (Fin m)
  cuts : List (Fin m)

noncomputable def corridorSweepStep (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (v : Fin G.n) (st : CorridorSweepState G.n G.m) : Comp (CorridorSweepState G.n G.m) :=
  Comp.bind (Comp.emit .arrayRead (parent v)) fun pv =>
    Comp.bind (Comp.emit .branch pv) fun parentV =>
      match parentV with
      | none => Comp.emitN .arrayWrite 2
          { st with nearest := Function.update st.nearest v v
                    maximum := Function.update st.maximum v none }
      | some p =>
        Comp.bind (Comp.emit .arrayRead (st.nearest p)) fun nearest =>
          Comp.bind (Comp.emit .arrayRead (st.maximum p)) fun old =>
            Comp.bind (Comp.emit .arrayRead (edge v)) fun incoming =>
              Comp.bind (extendCorridorMaximum G incoming old) fun maximum =>
                Comp.bind (Comp.emit .arrayRead (pivot v)) fun marked =>
                  Comp.bind (Comp.emit .branch marked) fun stop =>
                    if stop then
                      Comp.bind (Comp.emit .branch maximum) fun cut =>
                        Comp.emitN .arrayWrite 3
                          { nearest := Function.update st.nearest v v
                            maximum := Function.update st.maximum v none
                            cuts := match cut with | none => st.cuts | some e => e :: st.cuts }
                    else Comp.emitN .arrayWrite 2
                      { st with nearest := Function.update st.nearest v nearest
                                maximum := Function.update st.maximum v maximum }

theorem corridorSweepStep_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (v : Fin G.n) (st : CorridorSweepState G.n G.m) :
    (corridorSweepStep G parent edge pivot v st).cost ≤ 23 := by
  unfold corridorSweepStep
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases hp : parent v with
  | none => simp
  | some p =>
    have hc := extendCorridorMaximum_cost G (edge v) (st.maximum p)
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases hm : pivot v <;>
      simp only [hm,Bool.false_eq_true,↓reduceIte,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    all_goals simp only [Comp.emitN_cost]; omega

noncomputable def corridorSweep (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool) :
    List (Fin G.n) → CorridorSweepState G.n G.m → Comp (CorridorSweepState G.n G.m)
  | [], st => Comp.pure st
  | v :: vs, st => Comp.bind (corridorSweepStep G parent edge pivot v st) fun next =>
      corridorSweep G parent edge pivot vs next

theorem corridorSweep_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (vs : List (Fin G.n)) (st : CorridorSweepState G.n G.m) :
    (corridorSweep G parent edge pivot vs st).cost ≤ 23 * vs.length := by
  induction vs generalizing st with
  | nil => simp [corridorSweep]
  | cons v vs ih =>
    have h := corridorSweepStep_cost G parent edge pivot v st
    have ht := ih (corridorSweepStep G parent edge pivot v st).val
    simp only [corridorSweep,Comp.bind_cost',List.length_cons]
    omega

theorem pivotSetA_median_mem (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
    (p₁ p₂ p₃ m : Fin G.n)
    (hp₁A : p₁ ∈ pivotSetA G T b) (hp₂A : p₂ ∈ pivotSetA G T b)
    (hp₃A : p₃ ∈ pivotSetA G T b)
    (hm12 : m ∈ (treePath T p₁ p₂).support)
    (hm23 : m ∈ (treePath T p₂ p₃).support)
    (hm31 : m ∈ (treePath T p₃ p₁).support) : m ∈ pivotSetA G T b := by
  by_cases hm_ne1 : m = p₁
  · simpa only [hm_ne1] using hp₁A
  by_cases hm_ne2 : m = p₂
  · simpa only [hm_ne2] using hp₂A
  by_cases hm_ne3 : m = p₃
  · simpa only [hm_ne3] using hp₃A
  have hp₁S := pivotSetA_subset_steinerSet G T b hp₁A
  have hp₂S := pivotSetA_subset_steinerSet G T b hp₂A
  have hp₃S := pivotSetA_subset_steinerSet G T b hp₃A
  have hmS := steinerSet_convex G T b hp₁S hp₂S m hm12
  cases hmp1 : treePath T m p₁ with
  | nil _ => exact absurd rfl hm_ne1
  | cons e₁ hst₁ r₁ =>
    rename_i u₁
    cases hmp2 : treePath T m p₂ with
    | nil _ => exact absurd rfl hm_ne2
    | cons e₂ hst₂ r₂ =>
      rename_i u₂
      cases hmp3 : treePath T m p₃ with
      | nil _ => exact absurd rfl hm_ne3
      | cons e₃ hst₃ r₃ =>
        rename_i u₃
        have he1T : e₁ ∈ T.edges := by have := treePath_usesOnly T m p₁; rw [hmp1] at this; exact this.1
        have he2T : e₂ ∈ T.edges := by have := treePath_usesOnly T m p₂; rw [hmp2] at this; exact this.1
        have he3T : e₃ ∈ T.edges := by have := treePath_usesOnly T m p₃; rw [hmp3] at this; exact this.1
        have hu1S : u₁ ∈ steinerSet G T b :=
          steinerSet_convex G T b hmS hp₁S u₁ (by rw [hmp1]; exact List.mem_cons_of_mem _ r₁.head_mem_support)
        have hu2S : u₂ ∈ steinerSet G T b :=
          steinerSet_convex G T b hmS hp₂S u₂ (by rw [hmp2]; exact List.mem_cons_of_mem _ r₂.head_mem_support)
        have hu3S : u₃ ∈ steinerSet G T b :=
          steinerSet_convex G T b hmS hp₃S u₃ (by rw [hmp3]; exact List.mem_cons_of_mem _ r₃.head_mem_support)
        -- Helper to show `uᵢ ≠ uⱼ` since `m ∈ (treePath T pᵢ pⱼ).support`:
        have hne_u : ∀ {pi pj ui uj : Fin G.n} {ei ej : Fin G.m}
            {hi : G.toMultigraph.EdgeStep m ui ei} {hj : G.toMultigraph.EdgeStep m uj ej}
            {ri : G.toMultigraph.Walk ui pi} {rj : G.toMultigraph.Walk uj pj},
            m ∈ (treePath T pi pj).support →
            treePath T m pi = .cons ei hi ri →
            treePath T m pj = .cons ej hj rj → ui ≠ uj := by
          intro pi pj ui uj ei ej hi hj ri rj hmij hti htj heq
          subst heq
          have hsp := treePath_split T hmij
          have hnd := treePath_nodup T pi pj
          rw [← hsp] at hnd
          have h1in : ui ∈ (treePath T pi m).support := by
            rw [← treePath_reverse T m pi, walk_support_reverse_mem, hti]
            exact List.mem_cons_of_mem _ ri.head_mem_support
          have h2in : ui ∈ (treePath T m pj).support := by
            rw [htj]; exact List.mem_cons_of_mem _ rj.head_mem_support
          have hui_ne_m : ui ≠ m := by
            have := treePath_nodup T m pi; rw [hti] at this
            exact fun h => (List.nodup_cons.mp this).1 (h ▸ ri.head_mem_support)
          have hdup : ∀ {a₁ a₂ a₃ : Fin G.n} (p : G.toMultigraph.Walk a₁ a₂)
              (q : G.toMultigraph.Walk a₂ a₃) (w : Fin G.n),
              (p.append q).support.Nodup → w ∈ p.support → w ∈ q.support → w = a₂ := by
            intro a₁ a₂ a₃ p q w hnpq hwp hwq
            induction p with
            | nil _ => simp only [Multigraph.Walk.support, List.mem_singleton] at hwp; exact hwp
            | cons _ _ r ih =>
              simp only [Multigraph.Walk.append, Multigraph.Walk.support, List.nodup_cons] at hnpq
              simp only [Multigraph.Walk.support, List.mem_cons] at hwp
              rcases hwp with rfl | hwr
              · exfalso; exact hnpq.1 ((walk_support_append_mem r q w).mpr (Or.inr hwq))
              · exact ih q hnpq.2 hwr hwq
          exact hui_ne_m (hdup (treePath T pi m) (treePath T m pj) ui hnd h1in h2in)
        have hu12 : u₁ ≠ u₂ := hne_u hm12 hmp1 hmp2
        have hu23 : u₂ ≠ u₃ := hne_u hm23 hmp2 hmp3
        have hu31 : u₃ ≠ u₁ := hne_u hm31 hmp3 hmp1
        have hsub : ({u₁, u₂, u₃} : Finset (Fin G.n)) ⊆ steinerNeighbors G T b m := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1S, e₁, he1T, hst₁⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2S, e₂, he2T, hst₂⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3S, e₃, he3T, hst₃⟩
        have hcard3 : 3 ≤ (steinerNeighbors G T b m).card := by
          have h3 : ({u₁, u₂, u₃} : Finset (Fin G.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hu12, hu31.symm]),
                Finset.card_pair hu23]
          rw [← h3]; exact Finset.card_le_card hsub
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m,hmS,hcard3⟩)

theorem corridor_ancestor_comparable (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (root p q : Fin G.n) (hr : root ∈ pivotSetA G T b)
    (hc : IsCorridor G T (pivotSetA G T b) p q) :
    (rootedOfTree T root).IsAncestor p q ∨
      (rootedOfTree T root).IsAncestor q p := by
  obtain ⟨m,hm12,hm23,hm31⟩ := treePath_median T p q root
  have hm := pivotSetA_median_mem G T b p q root m hc.1 hc.2.1 hr hm12 hm23 hm31
  rcases hc.2.2.2 m hm12 hm with hmp | hmq
  · left
    apply (rootedOfTree_ancestor_iff_root_path G T root p q).mpr
    rw [← hmp]
    rw [← treePath_reverse T q root,walk_support_reverse_mem]
    exact hm23
  · right
    apply (rootedOfTree_ancestor_iff_root_path G T root q p).mpr
    rw [← hmq]
    exact hm31

/-- Proof reference for the inclusive nearest marked ancestor; executable corridor
construction uses the cached `nearest` array rather than this recursive function. -/
noncomputable def nearestMarkedAncestor {n : ℕ} (F : RootedTree n)
    (marked : Fin n → Bool) (v : Fin n) : Fin n :=
  if marked v then v else
    match hp : F.parent v with
    | none => v
    | some p => nearestMarkedAncestor F marked p
termination_by F.depth v
decreasing_by have hh := F.depth_parent v p hp; omega

theorem nearestMarkedAncestor_spec {n : ℕ} (F : RootedTree n)
    (marked : Fin n → Bool) (hroot : ∀ v, F.parent v = none → marked v = true)
    (v : Fin n) :
    let a := nearestMarkedAncestor F marked v
    marked a = true ∧ F.IsAncestor a v ∧
      ∀ z, F.IsAncestor a z → F.IsAncestor z v → marked z = true → z = a := by
  have hg : ∀ d (v : Fin n), F.depth v = d →
      let a := nearestMarkedAncestor F marked v
      marked a = true ∧ F.IsAncestor a v ∧
        ∀ z, F.IsAncestor a z → F.IsAncestor z v → marked z = true → z = a := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hd
      by_cases hv : marked v = true
      · rw [nearestMarkedAncestor,if_pos hv]
        exact ⟨hv,F.isAncestor_refl v,fun z hvz hzv _ => F.isAncestor_antisymm hzv hvz⟩
      · cases hp : F.parent v with
        | none => exact False.elim (hv (hroot v hp))
        | some p =>
          have hdep := F.depth_parent v p hp
          have hi := ih (F.depth p) (by omega) p rfl
          rw [nearestMarkedAncestor,if_neg hv,hp]
          refine ⟨hi.1,F.isAncestor_trans hi.2.1 (F.isAncestor_parent hp),?_⟩
          intro z haz hzv hmz
          have hne : z ≠ v := by intro he; subst z; exact hv hmz
          exact hi.2.2 z haz (F.isAncestor_of_parent_ne hp hzv hne) hmz
  exact hg (F.depth v) v rfl

theorem treePath_parent_ancestor_cons (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (r v p a : Fin G.n) (hp : treeParent T r v = some p)
    (ha : (rootedOfTree T r).IsAncestor a p) :
    ∃ e ∈ T.edges, ∃ hs : G.toMultigraph.EdgeStep v p e,
      treeParentEdge T r v = some e ∧ treePath T v a = .cons e hs (treePath T p a) := by
  obtain ⟨e,he,hs,hedge,_,_⟩ := treeParent_some_spec T r v p hp
  have har : a ∈ (treePath T p r).support := by
    rw [← treePath_reverse T r p,walk_support_reverse_mem]
    exact (rootedOfTree_ancestor_iff_root_path G T r a p).mp ha
  have hsplit := treePath_split T har
  have hnot : v ∉ (treePath T p a).support := by
    intro hv
    have hvr : v ∈ (treePath T p r).support := by
      rw [← hsplit]
      exact (walk_support_append_mem _ _ v).mpr (Or.inl hv)
    have hav : (rootedOfTree T r).IsAncestor v p := by
      apply (rootedOfTree_ancestor_iff_root_path G T r v p).mpr
      rw [← treePath_reverse T p r,walk_support_reverse_mem]
      exact hvr
    have hd := (rootedOfTree T r).depth_parent v p hp
    have := hav.1
    omega
  refine ⟨e,he,hs,hedge,?_⟩
  exact (treePath_unique T (.cons e hs (treePath T p a))
    (List.nodup_cons.mpr ⟨hnot,treePath_nodup T p a⟩)
    ⟨he,treePath_usesOnly T p a⟩).symm

theorem treePath_ancestor_interval (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (r a v z : Fin G.n) (ha : (rootedOfTree T r).IsAncestor a v)
    (hz : z ∈ (treePath T v a).support) :
    (rootedOfTree T r).IsAncestor a z ∧ (rootedOfTree T r).IsAncestor z v := by
  have hg : ∀ d (v : Fin G.n), (rootedOfTree T r).depth v = d →
      ∀ a, (rootedOfTree T r).IsAncestor a v → ∀ z ∈ (treePath T v a).support,
        (rootedOfTree T r).IsAncestor a z ∧ (rootedOfTree T r).IsAncestor z v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hd a ha z hz
      by_cases hav : a = v
      · subst a
        rw [treePath_self] at hz
        have hzv : z = v := by simpa [Multigraph.Walk.support] using hz
        subst z
        exact ⟨(rootedOfTree T r).isAncestor_refl v,(rootedOfTree T r).isAncestor_refl v⟩
      · cases hp : treeParent T r v with
        | none =>
          have hzero := (rootedOfTree T r).depth_root v hp
          have heq : (rootedOfTree T r).depth a = (rootedOfTree T r).depth v := by
            have := ha.1; omega
          exact False.elim (hav ((rootedOfTree T r).isAncestor_of_eq_depth ha
            ((rootedOfTree T r).isAncestor_refl v) heq))
        | some p =>
          have hap := (rootedOfTree T r).isAncestor_of_parent_ne hp ha hav
          obtain ⟨e,he,hs,hedge,hpath⟩ := treePath_parent_ancestor_cons G T r v p a hp hap
          rw [hpath] at hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨ha,(rootedOfTree T r).isAncestor_refl z⟩
          · have hdep := (rootedOfTree T r).depth_parent v p hp
            obtain ⟨haz,hzp⟩ := ih _ (by omega) p rfl a hap z hz
            exact ⟨haz,(rootedOfTree T r).isAncestor_trans hzp
              ((rootedOfTree T r).isAncestor_parent hp)⟩
  exact hg _ v rfl a ha z hz

theorem ancestor_comparable_common {n : ℕ} (F : RootedTree n)
    (a b v : Fin n) (ha : F.IsAncestor a v) (hb : F.IsAncestor b v) :
    F.IsAncestor a b ∨ F.IsAncestor b a := by
  have hsub : ∀ a b, F.IsAncestor a v → F.IsAncestor b v →
      F.depth a ≤ F.depth b → F.IsAncestor a b := by
    intro a b ha hb hle
    refine ⟨hle,?_⟩
    change F.ancestorUp b (F.depth b - F.depth a) = a
    calc
      _ = F.ancestorUp (F.ancestorUp v (F.depth v - F.depth b))
          (F.depth b - F.depth a) := congrArg
            (fun x => F.ancestorUp x (F.depth b - F.depth a)) hb.2.symm
      _ = F.ancestorUp v ((F.depth v - F.depth b) + (F.depth b - F.depth a)) :=
        F.ancestorUp_add _ _ _
      _ = a := by
        rw [show F.depth v - F.depth b + (F.depth b - F.depth a) =
          F.depth v - F.depth a by have := hb.1; omega]
        exact ha.2
  rcases le_total (F.depth a) (F.depth b) with h | h
  · exact Or.inl (hsub a b ha hb h)
  · exact Or.inr (hsub b a hb ha h)

theorem nearestProperAncestor_isCorridor (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (r v p : Fin G.n)
    (hr : r ∈ pivotSetA G T b) (hv : v ∈ pivotSetA G T b)
    (hp : treeParent T r v = some p) :
    let marked := fun z => decide (z ∈ pivotSetA G T b)
    let a := nearestMarkedAncestor (rootedOfTree T r) marked p
    IsCorridor G T (pivotSetA G T b) a v := by
  dsimp only
  let marked := fun z => decide (z ∈ pivotSetA G T b)
  let a := nearestMarkedAncestor (rootedOfTree T r) marked p
  have hroot : ∀ z, (rootedOfTree T r).parent z = none → marked z = true := by
    intro z hz
    have hzr := (treeParent_eq_none_iff T r z).mp hz
    simp [marked,hzr,hr]
  obtain ⟨hma,hap,hnearest⟩ := nearestMarkedAncestor_spec (rootedOfTree T r) marked hroot p
  have haq := (rootedOfTree T r).isAncestor_trans hap ((rootedOfTree T r).isAncestor_parent hp)
  have hav : a ≠ v := by
    intro he
    have hdep := (rootedOfTree T r).depth_parent v p hp
    have hh := hap.1
    change (rootedOfTree T r).depth a ≤ _ at hh
    rw [he] at hh
    omega
  refine ⟨of_decide_eq_true hma,hv,hav,?_⟩
  intro z hz hzm
  by_cases hzv : z = v
  · exact Or.inr hzv
  · have hreverse : z ∈ (treePath T v a).support := by
      rw [← treePath_reverse T a v,walk_support_reverse_mem]
      exact hz
    obtain ⟨haz,hzq⟩ := treePath_ancestor_interval G T r a v z haq hreverse
    have hzp := (rootedOfTree T r).isAncestor_of_parent_ne hp hzq hzv
    exact Or.inl (hnearest z haz hzp (decide_eq_true hzm))

theorem nearestProperAncestor_eq_of_corridor (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (r x v p : Fin G.n)
    (hr : r ∈ pivotSetA G T b)
    (hc : IsCorridor G T (pivotSetA G T b) x v)
    (hxv : (rootedOfTree T r).IsAncestor x v)
    (hp : treeParent T r v = some p) :
    nearestMarkedAncestor (rootedOfTree T r)
      (fun z => decide (z ∈ pivotSetA G T b)) p = x := by
  let marked := fun z => decide (z ∈ pivotSetA G T b)
  let a := nearestMarkedAncestor (rootedOfTree T r) marked p
  have hroot : ∀ z, (rootedOfTree T r).parent z = none → marked z = true := by
    intro z hz
    have hzr := (treeParent_eq_none_iff T r z).mp hz
    simp [marked,hzr,hr]
  obtain ⟨hma,hap,hnearest⟩ := nearestMarkedAncestor_spec (rootedOfTree T r) marked hroot p
  have hxp := (rootedOfTree T r).isAncestor_of_parent_ne hp hxv hc.2.2.1
  have hav : a ≠ v := by
    intro he
    have hdep := (rootedOfTree T r).depth_parent v p hp
    have hh := hap.1
    change (rootedOfTree T r).depth a ≤ _ at hh
    rw [he] at hh
    omega
  rcases ancestor_comparable_common (rootedOfTree T r) a x p hap hxp with hax | hxa
  · exact (hnearest x hax hxp (decide_eq_true hc.1)).symm
  · have haq := (rootedOfTree T r).isAncestor_trans hap ((rootedOfTree T r).isAncestor_parent hp)
    have hpath := rootedOfTree_mem_treePath_of_isAncestor T r x v hxv a hxa haq
    rcases hc.2.2.2 a hpath (of_decide_eq_true hma) with he | he
    · exact he
    · exact False.elim (hav he)

theorem corridorSweepStep_nearest (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (v z : Fin G.n) (st : CorridorSweepState G.n G.m) :
    (corridorSweepStep G parent edge pivot v st).val.nearest z =
      if z = v then
        match parent v with
        | none => v
        | some p => if pivot v then v else st.nearest p
      else st.nearest z := by
  unfold corridorSweepStep
  simp only [Comp.bind_val',Comp.emit_val]
  cases hp : parent v with
  | none => simp [Comp.emitN_val,Function.update_apply]
  | some p =>
    simp only [Comp.bind_val',Comp.emit_val]
    cases hm : pivot v <;>
      simp [hm,Comp.bind_val',Comp.emit_val,Comp.emitN_val,Function.update_apply]

theorem corridorSweep_nearest_correct (G : Multigraph) (F : RootedTree G.n)
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (hroot : ∀ v, F.parent v = none → pivot v = true)
    (rank : Fin G.n → ℕ) (hparent : ∀ v p, F.parent v = some p → rank p < rank v)
    (vs : List (Fin G.n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
    (st : CorridorSweepState G.n G.m)
    (hi : ∀ v, v ∉ vs → st.nearest v = nearestMarkedAncestor F pivot v) :
    (corridorSweep G F.parent edge pivot vs st).val.nearest = nearestMarkedAncestor F pivot := by
  induction vs generalizing st with
  | nil => funext v; exact hi v (by simp)
  | cons v vs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    have hv : (corridorSweepStep G F.parent edge pivot v st).val.nearest v =
        nearestMarkedAncestor F pivot v := by
      rw [corridorSweepStep_nearest,if_pos rfl]
      cases hp : F.parent v with
      | none => rw [nearestMarkedAncestor,if_pos (hroot v hp)]
      | some p =>
        have hn : p ∉ v :: vs := by
          intro hh
          have hl := hparent v p hp
          rcases List.mem_cons.mp hh with rfl | hh
          · omega
          · have := hhead p hh; omega
        rw [nearestMarkedAncestor]
        by_cases hm : pivot v = true
        · simp [hm]
        · simp only [hm,↓reduceIte]
          rw [hp]
          exact hi p hn
    simp only [corridorSweep,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases hzv : z = v
    · subst z; exact hv
    · rw [corridorSweepStep_nearest,if_neg hzv]
      exact hi z (by simp [hzv,hz])

noncomputable def corridorMaximumSpec (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (r : Fin G.n) (pivot : Fin G.n → Bool) (v : Fin G.n) : Option (Fin G.m) :=
  (scanCorridorMaximum G.toMultigraph
    (treePath T v (nearestMarkedAncestor (rootedOfTree T r) pivot v)).edgeList).val

theorem corridorMaximumSpec_marked (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (r : Fin G.n) (pivot : Fin G.n → Bool) (v : Fin G.n) (hv : pivot v = true) :
    corridorMaximumSpec G T r pivot v = none := by
  unfold corridorMaximumSpec
  rw [nearestMarkedAncestor,if_pos hv,treePath_self]
  rfl

theorem corridorMaximumSpec_parent (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (r : Fin G.n) (pivot : Fin G.n → Bool)
    (hroot : ∀ v, treeParent T r v = none → pivot v = true)
    (v p : Fin G.n) (hp : treeParent T r v = some p) (hv : pivot v ≠ true) :
    corridorMaximumSpec G T r pivot v =
      (extendCorridorMaximum G.toMultigraph (treeParentEdge T r v)
        (corridorMaximumSpec G T r pivot p)).val := by
  change (rootedOfTree T r).parent v = some p at hp
  have hanchor : nearestMarkedAncestor (rootedOfTree T r) pivot v =
      nearestMarkedAncestor (rootedOfTree T r) pivot p := by
    rw [nearestMarkedAncestor,if_neg hv,hp]
  have ha := (nearestMarkedAncestor_spec (rootedOfTree T r) pivot hroot p).2.1
  obtain ⟨e,he,hs,hedge,hpath⟩ := treePath_parent_ancestor_cons G T r v p _ hp ha
  unfold corridorMaximumSpec
  rw [hanchor,hpath]
  simp only [Multigraph.Walk.edgeList,scanCorridorMaximum_step,hedge]
  cases ht : (scanCorridorMaximum G.toMultigraph
    (treePath T p (nearestMarkedAncestor (rootedOfTree T r) pivot p)).edgeList).val <;>
    simp [extendCorridorMaximum,Comp.bind_val',Comp.emit_val,Comp.pure_val]

theorem corridorSweepStep_maximum (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (v z : Fin G.n) (st : CorridorSweepState G.n G.m) :
    (corridorSweepStep G parent edge pivot v st).val.maximum z =
      if z = v then
        match parent v with
        | none => none
        | some p => if pivot v then none else
            (extendCorridorMaximum G (edge v) (st.maximum p)).val
      else st.maximum z := by
  unfold corridorSweepStep
  simp only [Comp.bind_val',Comp.emit_val]
  cases hp : parent v with
  | none => simp [Comp.emitN_val,Function.update_apply]
  | some p =>
    simp only [Comp.bind_val',Comp.emit_val]
    cases hm : pivot v <;>
      simp [hm,Comp.bind_val',Comp.emit_val,Comp.emitN_val,Function.update_apply]

noncomputable def corridorEmitAt (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (target : Fin G.n → Option (Fin G.m)) (v : Fin G.n) : Option (Fin G.m) :=
  match parent v with
  | none => none
  | some p => if pivot v then (extendCorridorMaximum G (edge v) (target p)).val else none

theorem corridorSweepStep_cuts (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (v : Fin G.n) (st : CorridorSweepState G.n G.m) (e : Fin G.m) :
    e ∈ (corridorSweepStep G parent edge pivot v st).val.cuts ↔
      e ∈ st.cuts ∨ corridorEmitAt G parent edge pivot st.maximum v = some e := by
  unfold corridorSweepStep corridorEmitAt
  simp only [Comp.bind_val',Comp.emit_val]
  cases hp : parent v with
  | none => simp [Comp.emitN_val]
  | some p =>
    simp only [Comp.bind_val',Comp.emit_val]
    cases hm : pivot v <;>
      simp only [hm,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
    · simp
    · cases hmax : (extendCorridorMaximum G (edge v) (st.maximum p)).val <;>
        simp [List.mem_cons,eq_comm,or_comm]

theorem corridorSweep_maximum_cuts_correct (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n))
    (edge : Fin G.n → Option (Fin G.m)) (pivot : Fin G.n → Bool)
    (target : Fin G.n → Option (Fin G.m))
    (hrec : ∀ v, target v = match parent v with
      | none => none
      | some p => if pivot v then none else (extendCorridorMaximum G (edge v) (target p)).val)
    (rank : Fin G.n → ℕ) (hparent : ∀ v p, parent v = some p → rank p < rank v)
    (vs : List (Fin G.n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
    (st : CorridorSweepState G.n G.m) (hi : ∀ v, v ∉ vs → st.maximum v = target v) :
    (corridorSweep G parent edge pivot vs st).val.maximum = target ∧
      ∀ e, e ∈ (corridorSweep G parent edge pivot vs st).val.cuts ↔
        e ∈ st.cuts ∨ ∃ v ∈ vs, corridorEmitAt G parent edge pivot target v = some e := by
  induction vs generalizing st with
  | nil =>
    constructor
    · funext v; exact hi v (by simp)
    · intro e; simp [corridorSweep]
  | cons v vs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    have hc : ∀ p, parent v = some p → st.maximum p = target p := by
      intro p hp
      apply hi
      intro hh
      have hl := hparent v p hp
      rcases List.mem_cons.mp hh with rfl | hh
      · omega
      · have := hhead p hh; omega
    have hv : (corridorSweepStep G parent edge pivot v st).val.maximum v = target v := by
      rw [corridorSweepStep_maximum,if_pos rfl,hrec]
      cases hp : parent v with
      | none => rfl
      | some p => simp only [hc p hp]
    have hnext : ∀ z, z ∉ vs →
        (corridorSweepStep G parent edge pivot v st).val.maximum z = target z := by
      intro z hz
      by_cases hzv : z = v
      · subst z; exact hv
      · rw [corridorSweepStep_maximum,if_neg hzv]
        exact hi z (by simp [hzv,hz])
    have hemit : corridorEmitAt G parent edge pivot st.maximum v =
        corridorEmitAt G parent edge pivot target v := by
      unfold corridorEmitAt
      cases hp : parent v with
      | none => rfl
      | some p => simp only [hc p hp]
    obtain ⟨hmax,hcuts⟩ := ih htail (corridorSweepStep G parent edge pivot v st).val hnext
    simp only [corridorSweep,Comp.bind_val']
    refine ⟨hmax,?_⟩
    intro e
    rw [hcuts e,corridorSweepStep_cuts,hemit]
    simp only [List.mem_cons,exists_eq_or_imp]
    tauto

theorem corridorIncomingMaximum (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (r : Fin G.n) (pivot : Fin G.n → Bool)
    (hroot : ∀ v, treeParent T r v = none → pivot v = true)
    (v p : Fin G.n) (hp : treeParent T r v = some p) :
    (extendCorridorMaximum G.toMultigraph (treeParentEdge T r v)
      (corridorMaximumSpec G T r pivot p)).val =
    (scanCorridorMaximum G.toMultigraph
      (treePath T v (nearestMarkedAncestor (rootedOfTree T r) pivot p)).edgeList).val := by
  have ha := (nearestMarkedAncestor_spec (rootedOfTree T r) pivot hroot p).2.1
  obtain ⟨e,he,hs,hedge,hpath⟩ := treePath_parent_ancestor_cons G T r v p _ hp ha
  rw [hpath]
  simp only [Multigraph.Walk.edgeList,scanCorridorMaximum_step,hedge]
  unfold corridorMaximumSpec
  cases ht : (scanCorridorMaximum G.toMultigraph
    (treePath T p (nearestMarkedAncestor (rootedOfTree T r) pivot p)).edgeList).val <;>
    simp [extendCorridorMaximum,Comp.bind_val',Comp.emit_val,Comp.pure_val]

theorem corridorEmitAt_sound (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (r : Fin G.n) (hr : r ∈ pivotSetA G T b)
    (v : Fin G.n) (e : Fin G.m)
    (hemit : corridorEmitAt G.toMultigraph (treeParent T r) (treeParentEdge T r)
      (fun z => decide (z ∈ pivotSetA G T b))
      (corridorMaximumSpec G T r (fun z => decide (z ∈ pivotSetA G T b))) v = some e) :
    ∃ a, ∃ hne : a ≠ v, IsCorridor G T (pivotSetA G T b) a v ∧
      e = corridorCutEdge G T a v hne := by
  let pivot := fun z => decide (z ∈ pivotSetA G T b)
  have hroot : ∀ z, treeParent T r z = none → pivot z = true := by
    intro z hz
    have hzr := (treeParent_eq_none_iff T r z).mp hz
    simp [pivot,hzr,hr]
  unfold corridorEmitAt at hemit
  cases hp : treeParent T r v with
  | none => simp only [hp] at hemit; contradiction
  | some p =>
    rw [hp] at hemit
    by_cases hv : v ∈ pivotSetA G T b
    · simp only [decide_eq_true hv,↓reduceIte] at hemit
      rw [corridorIncomingMaximum G T r pivot hroot v p hp] at hemit
      let a := nearestMarkedAncestor (rootedOfTree T r) pivot p
      have hc := nearestProperAncestor_isCorridor G T b r v p hr hv hp
      change IsCorridor G T (pivotSetA G T b) a v at hc
      have hcanon := scanCorridorMaximum_canonical G T v a hc.2.2.1.symm
      change (scanCorridorMaximum G.toMultigraph (treePath T v a).edgeList).val = some e at hemit
      rw [hcanon] at hemit
      refine ⟨a,hc.2.2.1,hc,?_⟩
      have heq := Option.some.inj hemit
      exact heq.symm.trans (corridorCutEdge_symm G T v a hc.2.2.1.symm)
    · simp [hv] at hemit

theorem corridorEmitAt_complete (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (r x v : Fin G.n) (hr : r ∈ pivotSetA G T b)
    (hc : IsCorridor G T (pivotSetA G T b) x v)
    (hxv : (rootedOfTree T r).IsAncestor x v) :
    corridorEmitAt G.toMultigraph (treeParent T r) (treeParentEdge T r)
      (fun z => decide (z ∈ pivotSetA G T b))
      (corridorMaximumSpec G T r (fun z => decide (z ∈ pivotSetA G T b))) v =
        some (corridorCutEdge G T x v hc.2.2.1) := by
  let pivot := fun z => decide (z ∈ pivotSetA G T b)
  have hroot : ∀ z, treeParent T r z = none → pivot z = true := by
    intro z hz
    have hzr := (treeParent_eq_none_iff T r z).mp hz
    simp [pivot,hzr,hr]
  cases hp : treeParent T r v with
  | none =>
    have hzero := (rootedOfTree T r).depth_root v hp
    have hxeq : (rootedOfTree T r).depth x = (rootedOfTree T r).depth v := by
      have := hxv.1; omega
    exact False.elim (hc.2.2.1 ((rootedOfTree T r).isAncestor_of_eq_depth hxv
      ((rootedOfTree T r).isAncestor_refl v) hxeq))
  | some p =>
    unfold corridorEmitAt
    rw [hp]
    simp only [decide_eq_true hc.2.1,↓reduceIte]
    rw [corridorIncomingMaximum G T r pivot hroot v p hp]
    have hanchor := nearestProperAncestor_eq_of_corridor G T b r x v p hr hc hxv hp
    rw [hanchor,scanCorridorMaximum_canonical G T v x hc.2.2.1.symm]
    exact congrArg some (corridorCutEdge_symm G T v x hc.2.2.1.symm)

theorem corridorEmitAt_mem_cutEdgeSet (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (r : Fin G.n) (hr : r ∈ pivotSetA G T b) (e : Fin G.m) :
    (∃ v, corridorEmitAt G.toMultigraph (treeParent T r) (treeParentEdge T r)
      (fun z => decide (z ∈ pivotSetA G T b))
      (corridorMaximumSpec G T r (fun z => decide (z ∈ pivotSetA G T b))) v = some e) ↔
        e ∈ cutEdgeSet G T (pivotSetA G T b) := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,hne,hc,he⟩ := corridorEmitAt_sound G T b r hr v e hv
    apply Finset.mem_filter.mpr
    refine ⟨?_,a,v,hne,hc,he⟩
    rw [he]
    exact (corridorCutEdge_spec G T a v hne).2.1
  · intro he
    obtain ⟨_,a,v,hne,hc,he⟩ := Finset.mem_filter.mp he
    rcases corridor_ancestor_comparable G T b r a v hr hc with hav | hva
    · refine ⟨v,?_⟩
      rw [corridorEmitAt_complete G T b r a v hr hc hav,he]
    · refine ⟨a,?_⟩
      have hcv := isCorridor_symm G T hc
      rw [corridorEmitAt_complete G T b r v a hr hcv hva]
      rw [corridorCutEdge_symm G T v a hne.symm,he]

theorem corridorSweep_cutset_correct (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (r : Fin G.n) (hr : r ∈ pivotSetA G T b)
    (parent : Fin G.n → Option (Fin G.n)) (edge : Fin G.n → Option (Fin G.m))
    (pivot : Fin G.n → Bool) (hp : parent = treeParent T r)
    (he : edge = treeParentEdge T r) (hv : pivot = fun z => decide (z ∈ pivotSetA G T b))
    (order : ParentOrder parent) (initial : CorridorSweepState G.n G.m)
    (hcuts : initial.cuts = []) :
    (corridorSweep G.toMultigraph parent edge pivot order.vertices initial).val.cuts.toFinset =
      cutEdgeSet G T (pivotSetA G T b) := by
  subst parent edge pivot
  let pivot := fun z => decide (z ∈ pivotSetA G T b)
  let target := corridorMaximumSpec G T r pivot
  have hroot : ∀ z, treeParent T r z = none → pivot z = true := by
    intro z hz
    have hzr := (treeParent_eq_none_iff T r z).mp hz
    simp [pivot,hzr,hr]
  have hrec : ∀ v, target v = match treeParent T r v with
      | none => none
      | some p => if pivot v then none else
          (extendCorridorMaximum G.toMultigraph (treeParentEdge T r v) (target p)).val := by
    intro v
    cases hparent : treeParent T r v with
    | none => exact corridorMaximumSpec_marked G T r pivot v (hroot v hparent)
    | some p =>
      by_cases hmark : pivot v = true
      · simp only [hmark,↓reduceIte]
        exact corridorMaximumSpec_marked G T r pivot v hmark
      · simp only [hmark,↓reduceIte]
        exact corridorMaximumSpec_parent G T r pivot hroot v p hparent hmark
  have hnd := order.perm.symm.nodup (List.nodup_finRange G.n)
  have hsort : order.vertices.Pairwise fun u v =>
      order.vertices.idxOf u < order.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  have hcover : ∀ v, v ∈ order.vertices := fun v => order.perm.mem_iff.mpr (List.mem_finRange v)
  have hf := corridorSweep_maximum_cuts_correct G.toMultigraph (treeParent T r)
    (treeParentEdge T r) pivot target (fun v => by
      cases hp : treeParent T r v with
      | none => simpa only [hp] using hrec v
      | some p =>
        by_cases hm : pivot v = true <;> simpa only [hp,hm,↓reduceIte] using hrec v)
    (fun v => order.vertices.idxOf v)
    order.before order.vertices hsort initial (fun v hv => False.elim (hv (hcover v)))
  ext e
  rw [List.mem_toFinset,hf.2 e,hcuts]
  simp only [List.not_mem_nil,false_or]
  rw [← corridorEmitAt_mem_cutEdgeSet G T b r hr e]
  constructor
  · rintro ⟨v,_,hv⟩; exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩; exact ⟨v,hcover v,hv⟩

theorem corridorSweep_maximum_spec (G : PosGraph) (T : SpanningTree G.toMultigraph)
    (b : ℕ) (r : Fin G.n) (hr : r ∈ pivotSetA G T b)
    (parent : Fin G.n → Option (Fin G.n)) (edge : Fin G.n → Option (Fin G.m))
    (pivot : Fin G.n → Bool) (hp : parent = treeParent T r)
    (he : edge = treeParentEdge T r) (hv : pivot = fun z => decide (z ∈ pivotSetA G T b))
    (order : ParentOrder parent) (initial : CorridorSweepState G.n G.m)
    (hcuts : initial.cuts = []) :
    (corridorSweep G.toMultigraph parent edge pivot order.vertices initial).val.maximum =
      corridorMaximumSpec G T r pivot := by
  subst parent edge pivot
  let pivot := fun z => decide (z ∈ pivotSetA G T b)
  let target := corridorMaximumSpec G T r pivot
  have hroot : ∀ z, treeParent T r z = none → pivot z = true := by
    intro z hz
    have hzr := (treeParent_eq_none_iff T r z).mp hz
    simp [pivot,hzr,hr]
  have hrec : ∀ v, target v = match treeParent T r v with
      | none => none
      | some p => if pivot v then none else
          (extendCorridorMaximum G.toMultigraph (treeParentEdge T r v) (target p)).val := by
    intro v
    cases hparent : treeParent T r v with
    | none => exact corridorMaximumSpec_marked G T r pivot v (hroot v hparent)
    | some p =>
      by_cases hmark : pivot v = true
      · simp only [hmark,↓reduceIte]
        exact corridorMaximumSpec_marked G T r pivot v hmark
      · simp only [hmark,↓reduceIte]
        exact corridorMaximumSpec_parent G T r pivot hroot v p hparent hmark
  have hnd := order.perm.symm.nodup (List.nodup_finRange G.n)
  have hsort : order.vertices.Pairwise fun u v =>
      order.vertices.idxOf u < order.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  have hcover : ∀ v, v ∈ order.vertices := fun v => order.perm.mem_iff.mpr (List.mem_finRange v)
  have hf := corridorSweep_maximum_cuts_correct G.toMultigraph (treeParent T r)
    (treeParentEdge T r) pivot target (fun v => by
      cases hp : treeParent T r v with
      | none => simpa only [hp] using hrec v
      | some p =>
        by_cases hm : pivot v = true <;> simpa only [hp,hm,↓reduceIte] using hrec v)
    (fun v => order.vertices.idxOf v)
    order.before order.vertices hsort initial (fun v hv => False.elim (hv (hcover v)))
  exact hf.1

theorem corridorSweepStep_cuts_length (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (edge : Fin G.n → Option (Fin G.m))
    (pivot : Fin G.n → Bool) (v : Fin G.n) (st : CorridorSweepState G.n G.m) :
    (corridorSweepStep G parent edge pivot v st).val.cuts.length ≤ st.cuts.length + 1 := by
  unfold corridorSweepStep
  simp only [Comp.bind_val',Comp.emit_val]
  cases hp : parent v with
  | none => simp [Comp.emitN_val]
  | some p =>
    simp only [Comp.bind_val',Comp.emit_val]
    cases hm : pivot v <;>
      simp only [hm,Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
    · omega
    · cases (extendCorridorMaximum G (edge v) (st.maximum p)).val <;> simp

theorem corridorSweep_cuts_length (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (edge : Fin G.n → Option (Fin G.m))
    (pivot : Fin G.n → Bool) (vs : List (Fin G.n)) (st : CorridorSweepState G.n G.m) :
    (corridorSweep G parent edge pivot vs st).val.cuts.length ≤ st.cuts.length + vs.length := by
  induction vs generalizing st with
  | nil => simp [corridorSweep]
  | cons v vs ih =>
    have h := corridorSweepStep_cuts_length G parent edge pivot v st
    have ht := ih (corridorSweepStep G parent edge pivot v st).val
    simp only [corridorSweep,Comp.bind_val',List.length_cons]
    omega

structure OwnerCorridorData (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) where
  root : Fin G.n
  rooted : RootedEdgeTree T root
  pivot : Fin G.n → Bool
  pivot_spec : ∀ v, pivot v = true ↔ v ∈ pivotSetA G T b
  cuts : List (Fin G.m)
  cuts_spec : cuts.toFinset = cutEdgeSet G T (pivotSetA G T b)
  cuts_length : cuts.length ≤ G.n
  /-- Retained outputs of the actual corridor sweep, used when compressing pivots. -/
  nearest : Fin G.n → Fin G.n
  maximum : Fin G.n → Option (Fin G.m)
  nearest_spec : nearest = nearestMarkedAncestor rooted.forest pivot
  maximum_spec : maximum = corridorMaximumSpec G T root pivot
  root_pivot : root ∈ pivotSetA G T b

noncomputable def buildOwnerCorridors (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) : Comp (OwnerCorridorData G T b) := by
  let selected := buildInitialSeparator G T b
  let marks := selected.val.1
  have hne : marks ≠ [] := by
    intro he
    have hh := selected.val.2
    change marks.toFinset = markSetA0 G T b at hh
    rw [he] at hh
    exact (markSetA0_nonempty G T b).ne_empty hh.symm
  let rootRun := Comp.emit .arrayRead (marks.head hne)
  let r := rootRun.val
  have hr : r ∈ pivotSetA G T b := by
    apply markSetA0_subset_pivotSetA G T b
    rw [← selected.val.2]
    exact List.mem_toFinset.mpr (List.head_mem hne)
  let pivots := buildOwnerPivotFlags G T b
  let rooted := buildRootedEdgeTree T r
  let order := buildParentOrder rooted.val.forest.parent rooted.val.forest.depth
    (fun v p hp => by have := rooted.val.forest.depth_parent v p hp; omega)
  let initial : Comp (CorridorSweepState G.n G.m) := Comp.emitN .arrayWrite (2 * G.n)
    {nearest := fun _ => r,maximum := fun _ => none,cuts := []}
  let result := corridorSweep G.toMultigraph rooted.val.forest.parent rooted.val.edge
    pivots.val.1 order.val.vertices initial.val
  have hp : rooted.val.forest.parent = treeParent T r :=
    congrArg (fun F : RootedTree G.n => F.parent) rooted.val.forest_eq
  have hpivot : pivots.val.1 = fun z => decide (z ∈ pivotSetA G T b) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using pivots.val.2 z
  have hf := corridorSweep_cutset_correct G T b r hr rooted.val.forest.parent
    rooted.val.edge pivots.val.1 hp rooted.val.edge_eq hpivot order.val initial.val rfl
  have hlen := corridorSweep_cuts_length G.toMultigraph rooted.val.forest.parent
    rooted.val.edge pivots.val.1 order.val.vertices initial.val
  have horder : order.val.vertices.length = G.n := by
    simpa only [List.length_finRange] using order.val.perm.length_eq
  change result.val.cuts.length ≤ 0 + order.val.vertices.length at hlen
  have hbound : result.val.cuts.length ≤ G.n := by omega
  have hroot : ∀ v, rooted.val.forest.parent v = none → pivots.val.1 v = true := by
    intro v hv
    rw [hp] at hv
    have he := (treeParent_eq_none_iff T r v).mp hv
    apply (pivots.val.2 v).mpr
    simpa only [he] using hr
  have hnd := order.val.perm.symm.nodup (List.nodup_finRange G.n)
  have hsort : order.val.vertices.Pairwise fun u v =>
      order.val.vertices.idxOf u < order.val.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  have hnearest : result.val.nearest = nearestMarkedAncestor rooted.val.forest pivots.val.1 := by
    apply corridorSweep_nearest_correct G.toMultigraph rooted.val.forest rooted.val.edge
      pivots.val.1 hroot (fun v => order.val.vertices.idxOf v) order.val.before
      order.val.vertices hsort initial.val
    intro v hv
    exact False.elim (hv (order.val.perm.mem_iff.mpr (List.mem_finRange v)))
  have hmaximum : result.val.maximum = corridorMaximumSpec G T r pivots.val.1 :=
    corridorSweep_maximum_spec G T b r hr rooted.val.forest.parent rooted.val.edge
      pivots.val.1 hp rooted.val.edge_eq hpivot order.val initial.val rfl
  exact { val := ⟨r,rooted.val,pivots.val.1,pivots.val.2,result.val.cuts,hf,hbound,result.val.nearest,result.val.maximum,hnearest,hmaximum,hr⟩
          trace := selected.trace ++ rootRun.trace ++ pivots.trace ++ rooted.trace ++
            order.trace ++ initial.trace ++ result.trace }

theorem buildOwnerCorridors_cost (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) :
    (buildOwnerCorridors G T b).cost ≤ 500 * G.n + 50 := by
  let selected := buildInitialSeparator G T b
  have hne : selected.val.1 ≠ [] := by
    intro he
    have hh := selected.val.2
    rw [he] at hh
    exact (markSetA0_nonempty G T b).ne_empty hh.symm
  let r := selected.val.1.head hne
  let pivots := buildOwnerPivotFlags G T b
  let rooted := buildRootedEdgeTree T r
  let hdepth : ∀ v p, rooted.val.forest.parent v = some p →
      rooted.val.forest.depth p < rooted.val.forest.depth v :=
    fun v p hp => by have := rooted.val.forest.depth_parent v p hp; omega
  let order := buildParentOrder rooted.val.forest.parent rooted.val.forest.depth hdepth
  let initial : Comp (CorridorSweepState G.n G.m) := Comp.emitN .arrayWrite (2 * G.n)
    {nearest := fun _ => r,maximum := fun _ => none,cuts := []}
  let result := corridorSweep G.toMultigraph rooted.val.forest.parent rooted.val.edge
    pivots.val.1 order.val.vertices initial.val
  have hs := buildInitialSeparator_cost G T b
  have hp := buildOwnerPivotFlags_cost G T b
  have hr := buildRootedEdgeTree_cost T r
  have ho := buildParentOrder_cost rooted.val.forest.parent rooted.val.forest.depth hdepth
  have hl := corridorSweep_cost G.toMultigraph rooted.val.forest.parent rooted.val.edge
    pivots.val.1 order.val.vertices initial.val
  have hlen : order.val.vertices.length = G.n := by
    simpa only [List.length_finRange] using order.val.perm.length_eq
  rw [hlen] at hl
  have hi : initial.cost = 2 * G.n := by simp [initial]
  change selected.cost ≤ _ at hs
  change pivots.cost ≤ _ at hp
  change rooted.cost ≤ _ at hr
  change order.cost ≤ _ at ho
  change result.cost ≤ _ at hl
  change (selected.trace ++ [Op.arrayRead] ++ pivots.trace ++ rooted.trace ++
    order.trace ++ initial.trace ++ result.trace).length ≤ _
  simp only [List.length_append,List.length_singleton]
  change selected.cost + 1 + pivots.cost + rooted.cost + order.cost + initial.cost + result.cost ≤ _
  omega

end SSSP.Local
