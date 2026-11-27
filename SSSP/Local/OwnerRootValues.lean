import SSSP.Outer.TreeRootValues
import SSSP.Local.OwnerAssignmentConstruction

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

private def ownerWalkParent {G : Multigraph} {v root : Fin G.n} (p : G.Walk v root) : Option (Fin G.n) :=
  match p with
  | .nil _ => none
  | @Multigraph.Walk.cons _ _ u _ _ _ _ => some u

theorem ownerSearchParent_eq_treeParent {G : Multigraph} (T : SpanningTree G)
    (parent : Fin G.n → Option (Fin G.n)) (owner : Fin G.n → Fin G.n) (rank : Fin G.n → ℕ)
    (hroot : ∀ v, parent v = none → owner v = v)
    (harc : ∀ v p, parent v = some p → ∃ e ∈ T.edges, G.EdgeStep v p e)
    (howner : ∀ v p, parent v = some p → owner v = owner p)
    (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    ∀ v, parent v = treeParent T (owner v) v := by
  have hpaths : ∀ k (v : Fin G.n), rank v = k →
      ∃ p : G.Walk v (owner v), WalkUsesOnly T.edges p ∧ p.support.Nodup ∧
        (∀ x ∈ p.support, rank x ≤ rank v) ∧ ownerWalkParent p = parent v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      cases hpv : parent v with
      | none =>
        have hvr := hroot v hpv
        rw [hvr]
        refine ⟨.nil v,trivial,List.nodup_singleton _,?_,?_⟩
        · intro x hx
          have hxv : x = v := by simpa only [Multigraph.Walk.support,List.mem_singleton] using hx
          subst x
          exact le_rfl
        · rfl
      | some p =>
        obtain ⟨e,he,hstep⟩ := harc v p hpv
        have hlt := hrank v p hpv
        have htail := ih (rank p) (by omega) p rfl
        have hsame := howner v p hpv
        have htail' : ∃ q : G.Walk p (owner v), WalkUsesOnly T.edges q ∧ q.support.Nodup ∧
            (∀ x ∈ q.support, rank x ≤ rank p) ∧ ownerWalkParent q = parent p := by
          exact hsame.symm ▸ htail
        obtain ⟨q,hq,hnd,hqrank,hhead⟩ := htail'
        refine ⟨.cons e hstep q,⟨he,hq⟩,?_,?_,?_⟩
        · apply List.nodup_cons.mpr
          constructor
          · intro hmem
            have hh := hqrank v hmem
            omega
          · exact hnd
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact (hqrank x hx).trans hlt.le
        · rfl
  intro v
  obtain ⟨p,huse,hnd,_,hhead⟩ := hpaths (rank v) v rfl
  have heq := treePath_unique T p hnd huse
  rw [heq] at hhead
  change treeParent T (owner v) v = parent v at hhead
  exact hhead.symm

theorem scanOwnerParentWeights_correct {G : Multigraph} (T : SpanningTree G)
    (parent : Fin G.n → Option (Fin G.n)) (owner : Fin G.n → Fin G.n)
    (rank : Fin G.n → ℕ) (es : List (Fin G.m))
    (hsubset : ∀ e ∈ es, e ∈ T.edges)
    (hroot : ∀ v, parent v = none → owner v = v)
    (harc : ∀ v p, parent v = some p → ∃ e ∈ es, G.EdgeStep v p e)
    (howner : ∀ v p, parent v = some p → owner v = owner p)
    (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    (scanTreeEdgeWeights G parent es).val = fun v => canonicalParentWeight T (owner v) v := by
  have hparent := ownerSearchParent_eq_treeParent T parent owner rank hroot
    (fun v p hp => by obtain ⟨e,he,hs⟩ := harc v p hp; exact ⟨e,hsubset e he,hs⟩) howner hrank
  funext v
  cases hp : parent v with
  | none =>
    have hz : (scanTreeEdgeWeights G parent es).val v = 0 := by
      apply scanTreeEdgeWeights_untouched
      intro e he htarget
      obtain ⟨p,hp',_⟩ := orientedTreeTarget_spec G parent e v htarget
      rw [hp] at hp'
      contradiction
    rw [hz,hroot v hp]
    unfold canonicalParentWeight treeParentEdge
    rw [treePath_self]
  | some p =>
    have hcanonical : treeParent T (owner v) v = some p := (hparent v).symm.trans hp
    apply scanTreeEdgeWeights_hit
    · intro e he htarget
      obtain ⟨q,hq,hstep⟩ := orientedTreeTarget_spec G parent e v htarget
      have hqp : q = p := Option.some.inj (hq.symm.trans hp)
      subst q
      exact (canonicalParentWeight_eq_of_treeEdge T (owner v) v p e hcanonical
        (hsubset e he) hstep).symm
    · obtain ⟨e,he,hstep⟩ := harc v p hp
      exact ⟨e,he,orientedTreeTarget_of_parent G parent rank hrank e v p hp hstep⟩

theorem ownerRootValues_recurrence {G : Multigraph} (T : SpanningTree G)
    (parent : Fin G.n → Option (Fin G.n)) (owner : Fin G.n → Fin G.n)
    (rank : Fin G.n → ℕ)
    (hroot : ∀ v, parent v = none → owner v = v)
    (harc : ∀ v p, parent v = some p → ∃ e ∈ T.edges, G.EdgeStep v p e)
    (howner : ∀ v p, parent v = some p → owner v = owner p)
    (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    ∀ v, match parent v with
      | none => D_T T (owner v) v = 0 ∧ b_T T (owner v) v = 0
      | some p => D_T T (owner v) v = D_T T (owner p) p + canonicalParentWeight T (owner v) v ∧
          b_T T (owner v) v = max (b_T T (owner p) p) (canonicalParentWeight T (owner v) v) := by
  have hparent := ownerSearchParent_eq_treeParent T parent owner rank hroot harc howner hrank
  intro v
  have hrec := canonicalRootValues_recurrence T (owner v) v
  rw [← hparent v] at hrec
  cases hp : parent v with
  | none => simpa only [hp] using hrec
  | some p =>
    simp only [hp] at hrec
    simpa only [howner v p hp] using hrec

noncomputable def computeOwnerRootValues (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m))
    (rank : Fin G.n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    Comp ((Fin G.n → ℝ) × (Fin G.n → ℝ)) :=
  Comp.bind (scanTreeEdgeWeights G parent es) fun weights =>
    Comp.bind (buildParentOrder parent rank hrank) fun order =>
      Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
        Comp.bind (Comp.emitN .arrayWrite (2 * G.n) ((fun _ => zero),(fun _ => zero))) fun initial =>
          rootValueLoop parent weights order.vertices initial

theorem computeOwnerRootValues_correct {G : Multigraph} (T : SpanningTree G)
    (parent : Fin G.n → Option (Fin G.n)) (owner : Fin G.n → Fin G.n)
    (rank : Fin G.n → ℕ) (es : List (Fin G.m))
    (hsubset : ∀ e ∈ es, e ∈ T.edges)
    (hroot : ∀ v, parent v = none → owner v = v)
    (harc : ∀ v p, parent v = some p → ∃ e ∈ es, G.EdgeStep v p e)
    (howner : ∀ v p, parent v = some p → owner v = owner p)
    (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    ∀ v, (computeOwnerRootValues G parent es rank hrank).val.1 v = D_T T (owner v) v ∧
      (computeOwnerRootValues G parent es rank hrank).val.2 v = b_T T (owner v) v := by
  let weights := (scanTreeEdgeWeights G parent es).val
  let order := (buildParentOrder parent rank hrank).val
  have hw := scanOwnerParentWeights_correct T parent owner rank es hsubset hroot harc howner hrank
  have hrec : ∀ v, match parent v with
      | none => D_T T (owner v) v = 0 ∧ b_T T (owner v) v = 0
      | some p => D_T T (owner v) v = D_T T (owner p) p + weights v ∧
          b_T T (owner v) v = max (b_T T (owner p) p) (weights v) := by
    intro v
    dsimp only [weights]
    rw [hw]
    exact ownerRootValues_recurrence T parent owner rank hroot
      (fun v p hp => by obtain ⟨e,he,hs⟩ := harc v p hp; exact ⟨e,hsubset e he,hs⟩)
      howner hrank v
  have hnd := order.perm.symm.nodup (List.nodup_finRange G.n)
  have hsort : order.vertices.Pairwise fun u v => order.vertices.idxOf u < order.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  change ∀ v, (rootValueLoop parent weights order.vertices ((fun _ => 0),(fun _ => 0))).val.1 v = _ ∧ _
  apply rootValueLoop_correct parent weights (fun v => D_T T (owner v) v)
    (fun v => b_T T (owner v) v) (fun v => by cases hp : parent v <;> simpa only [hp] using hrec v)
    (fun v => order.vertices.idxOf v) order.before order.vertices _ hsort
  intro v hv
  exact False.elim (hv (order.perm.mem_iff.mpr (List.mem_finRange v)))

theorem computeOwnerRootValues_cost (G : Multigraph)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m))
    (rank : Fin G.n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (hlen : es.length ≤ G.n) :
    (computeOwnerRootValues G parent es rank hrank).cost ≤ 46 * G.n + 2 := by
  let weights := (scanTreeEdgeWeights G parent es).val
  let ordering := buildParentOrder parent rank hrank
  have hw := scanTreeEdgeWeights_cost G parent es
  have ho := buildParentOrder_cost parent rank hrank
  have hl := rootValueLoop_cost parent weights ordering.val.vertices ((fun _ => 0),(fun _ => 0))
  have horder : ordering.val.vertices.length = G.n := by
    simpa only [List.length_finRange] using ordering.val.perm.length_eq
  rw [horder] at hl
  change ordering.cost ≤ _ at ho
  unfold computeOwnerRootValues
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,Comp.emitN_val]
  change (scanTreeEdgeWeights G parent es).cost + (ordering.cost + (1 + (2 * G.n +
    (rootValueLoop parent weights ordering.val.vertices ((fun _ => 0),(fun _ => 0))).cost))) ≤ _
  omega

structure OwnerRadiusData {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (A : OwnerAssignmentData G T b) where
  R : Fin G.n → ℝ
  r : Fin G.n → ℝ
  R_spec : ∀ v, R v = D_T T v (A.owner v)
  r_spec : ∀ v, r v = b_T T v (A.owner v)

noncomputable def buildOwnerRadiusData {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (A : OwnerAssignmentData G T b) : Comp (OwnerRadiusData A) := by
  let rank := A.acyclic.choose
  let hrank := A.acyclic.choose_spec
  let run := computeOwnerRootValues G.toMultigraph A.parent A.retained rank hrank
  have hsubset : ∀ e ∈ A.retained, e ∈ T.edges := by
    intro e he
    have hh : e ∈ ownerEdgeSet G T (pivotSetA G T b) := by
      rw [← A.retained_spec]
      exact List.mem_toFinset.mpr he
    exact Finset.sdiff_subset hh
  have hroot : ∀ v, A.parent v = none → A.owner v = v := by
    intro v hv
    rw [A.owner_spec]
    exact ownerOf_self_of_mem_A G T b (A.root_pivot v hv)
  have howner : ∀ v p, A.parent v = some p → A.owner v = A.owner p := by
    intro v p hp
    rw [A.owner_spec]
    apply (ownerOf_eq_iff_reachable G T b v p).mpr
    obtain ⟨e,he,hstep⟩ := A.parent_step v p hp
    apply reachableIn_of_edge (e := e) _ hstep
    rw [← A.retained_spec]
    exact List.mem_toFinset.mpr he
  have hf := computeOwnerRootValues_correct T A.parent A.owner rank A.retained
    hsubset hroot A.parent_step howner hrank
  exact { val := ⟨run.val.1,run.val.2,
            fun v => (hf v).1.trans (D_T_comm T (A.owner v) v),
            fun v => (hf v).2.trans (b_T_comm T (A.owner v) v)⟩
          trace := run.trace }

theorem buildOwnerRadiusData_cost {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (A : OwnerAssignmentData G T b) :
    (buildOwnerRadiusData A).cost ≤ 46 * G.n + 2 := by
  have hcard : A.retained.toFinset.card ≤ T.edges.card := by
    rw [A.retained_spec]
    exact Finset.card_le_card Finset.sdiff_subset
  rw [List.toFinset_card_of_nodup A.retained_nodup] at hcard
  have ht := T.card_edges G.n_pos
  have hlen : A.retained.length ≤ G.n := by omega
  exact computeOwnerRootValues_cost G.toMultigraph A.parent A.retained A.acyclic.choose
    A.acyclic.choose_spec hlen

end SSSP.Local
