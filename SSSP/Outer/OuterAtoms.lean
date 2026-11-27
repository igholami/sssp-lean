import SSSP.Outer.OuterAtomEquivalence
import SSSP.Outer.StoredOuterPartEdges
import SSSP.Primitives.PartitionMaterialization
import SSSP.Primitives.PartitionVertexPacking
import SSSP.Primitives.AdjacencyConstruction

/-! Outer parts use the numeric identifiers computed from selected block MST
edges, union-find and dense representative packing. Quotients are proof-only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 4a: Outer Parts and Replaceable Atoms -/

section OuterPartAtoms

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
  (ctx : OuterGridCtx D cert hmst)

/-- Setoid of `SameOuterPart` on `Fin (outerStateGraph D cert hmst).N`. -/
def outerPartSetoid : Setoid (Fin (outerStateGraph D cert hmst).N) where
  r := SameOuterPart D cert hmst ctx
  iseqv := ⟨sameOuterPart_refl D cert hmst ctx,
            fun h => sameOuterPart_symm D cert hmst ctx h,
            fun h1 h2 => sameOuterPart_trans D cert hmst ctx h1 h2⟩

/-- Execute block MST selection, strict-cutoff filtering, union-find and
representative packing. Both preparation and component traces are retained. -/
noncomputable def outerPartConstruction :
    Comp (DenseComponentPartition
      (buildStoredOuterPartEdges D cert hmst ctx (outerStateEquiv D cert hmst)).val) :=
  let edges := buildStoredOuterPartEdges D cert hmst ctx (outerStateEquiv D cert hmst)
  let components := buildDenseComponentPartition edges.val
  ⟨components.val,edges.trace++components.trace⟩

attribute [irreducible] outerPartConstruction

noncomputable def outerNumParts : ℕ := (outerPartConstruction D cert hmst ctx).val.size

noncomputable def outerPartOf (u : Fin (outerStateGraph D cert hmst).N) :
    Fin (outerNumParts D cert hmst ctx) := (outerPartConstruction D cert hmst ctx).val.part u

theorem outerPartOf_surj : Function.Surjective (outerPartOf D cert hmst ctx) := by
  intro p
  exact ⟨(outerPartConstruction D cert hmst ctx).val.representative p,
    (outerPartConstruction D cert hmst ctx).val.representative_part p⟩

theorem outerPartOf_eq_iff (u v : Fin (outerStateGraph D cert hmst).N) :
    outerPartOf D cert hmst ctx u = outerPartOf D cert hmst ctx v ↔
      SameOuterPart D cert hmst ctx u v := by
  exact ((outerPartConstruction D cert hmst ctx).val.same_iff u v).trans (by
    simpa only [Equiv.apply_symm_apply] using
      storedOuterPartUnion_iff D cert hmst ctx (outerStateEquiv D cert hmst) u v)

/-- Proof-only correspondence between the mathematical quotient and the
computed identifiers. The algorithm never addresses a quotient. -/
noncomputable def outerPartEquiv :
    Quotient (outerPartSetoid D cert hmst ctx) ≃ Fin (outerNumParts D cert hmst ctx) :=
  Equiv.ofBijective
    (Quotient.lift (outerPartOf D cert hmst ctx)
      (fun u v h => (outerPartOf_eq_iff D cert hmst ctx u v).mpr h)) (by
    constructor
    · intro a c hac
      induction a using Quotient.inductionOn with
      | h a =>
        induction c using Quotient.inductionOn with
        | h c =>
          exact Quotient.sound ((outerPartOf_eq_iff D cert hmst ctx a c).mp hac)
    · intro p
      obtain ⟨u,hu⟩ := outerPartOf_surj D cert hmst ctx p
      exact ⟨Quotient.mk _ u,hu⟩)

/-- Finset of states belonging to outer part `p`. -/
noncomputable def outerPartStates (p : Fin (outerNumParts D cert hmst ctx)) :
    Finset (Fin (outerStateGraph D cert hmst).N) :=
  Finset.univ.filter fun u => outerPartOf D cert hmst ctx u = p

theorem mem_outerPartStates_iff {u : Fin (outerStateGraph D cert hmst).N}
    {p : Fin (outerNumParts D cert hmst ctx)} :
    u ∈ outerPartStates D cert hmst ctx p ↔ outerPartOf D cert hmst ctx u = p := by
  simp [outerPartStates]

theorem outerPartStates_nonempty (p : Fin (outerNumParts D cert hmst ctx)) :
    (outerPartStates D cert hmst ctx p).Nonempty := by
  obtain ⟨u, hu⟩ := outerPartOf_surj D cert hmst ctx p
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

/-- Part `p` is a replaceable atom iff it contains at least 2 states. -/
noncomputable def outerIsAtom (p : Fin (outerNumParts D cert hmst ctx)) : Bool :=
  decide (2 ≤ (outerPartStates D cert hmst ctx p).card)

theorem outerPart_singleton_unique (p : Fin (outerNumParts D cert hmst ctx))
    (hs : outerIsAtom D cert hmst ctx p = false)
    {u v : Fin (outerStateGraph D cert hmst).N}
    (hu : outerPartOf D cert hmst ctx u = p) (hv : outerPartOf D cert hmst ctx v = p) :
    u = v := by
  have hlt : (outerPartStates D cert hmst ctx p).card < 2 := by
    simp only [outerIsAtom, decide_eq_false_iff_not, not_le] at hs; exact hs
  by_contra hne
  have hsub : ({u, v} : Finset _) ⊆ outerPartStates D cert hmst ctx p := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have h2 := Finset.card_pair hne
  have := Finset.card_le_card hsub
  omega

/-- Every atom part (`|p| ≥ 2`) lies inside a unique nonsingleton positive ordinary block `B`
with `< b` states. -/
theorem outerAtom_block_exists {p : Fin (outerNumParts D cert hmst ctx)}
    (hp : outerIsAtom D cert hmst ctx p = true) :
    ∃ B : Fin (outerRadialParams D cert hmst).numBlocks,
      2 ≤ blockSize (outerRadialParams D cert hmst) B ∧
      (∀ u : Fin (outerStateGraph D cert hmst).N, outerPartOf D cert hmst ctx u = p →
        ∃ ou : StateVertex (outerRadialParams D cert hmst),
          (outerStateEquiv D cert hmst).symm u = .ord ou ∧
          (outerRadialParams D cert hmst).blockOf ou = B) ∧
      (outerPartStates D cert hmst ctx p).card < b := by
  have h2 : 2 ≤ (outerPartStates D cert hmst ctx p).card := by
    simpa [outerIsAtom] using hp
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (outerPartStates D cert hmst ctx p).card)
  have hsame : SameOuterPart D cert hmst ctx u v :=
    (outerPartOf_eq_iff D cert hmst ctx u v).mp ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  rcases hsame with rfl | ⟨B, ou, ov, hns, hou, hov, houB, hovB, _⟩
  · exact absurd rfl huv
  · refine ⟨B, hns, ?_, ?_⟩
    · intro w hw
      have hsw : SameOuterPart D cert hmst ctx u w :=
        (outerPartOf_eq_iff D cert hmst ctx u w).mp ((Finset.mem_filter.mp hu).2.trans hw.symm)
      rcases hsw with rfl | ⟨B', ou', ow', _, hou', how', houB', howB', _⟩
      · exact ⟨ou, hou, houB⟩
      · have heq_o : ou = ou' := AugState.ord.inj (hou.symm.trans hou')
        subst heq_o
        have hBeq : B = B' := houB.symm.trans houB'
        subst hBeq
        exact ⟨ow', how', howB'⟩
    · have hspec := outer_subthreshold_atom_spec D cert hmst hns (ctx.blkCutoff_le_scale B) houB
      have hcard_lt : (Finset.univ.filter fun y =>
          OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ou) y).card < b := by
        convert hspec.2.2.2.2
      have hsub : (outerPartStates D cert hmst ctx p).image (outerStateEquiv D cert hmst).symm ⊆
          Finset.univ.filter fun y => OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ou) y := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hu_p : outerPartOf D cert hmst ctx u = p := (mem_outerPartStates_iff D cert hmst ctx).mp hu
        have hw_p : outerPartOf D cert hmst ctx w = p := (mem_outerPartStates_iff D cert hmst ctx).mp hw
        have hsw : SameOuterPart D cert hmst ctx u w :=
          (outerPartOf_eq_iff D cert hmst ctx u w).mp (hu_p.trans hw_p.symm)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hsw with rfl | ⟨B', ou', ow', _, hou', how', houB', _, hconn'⟩
        · rw [hou]; exact Relation.ReflTransGen.refl
        · have heq_o : ou = ou' := AugState.ord.inj (hou.symm.trans hou')
          subst heq_o
          have hBeq : B = B' := houB.symm.trans houB'
          subst hBeq
          rw [how']; exact hconn'
      calc (outerPartStates D cert hmst ctx p).card
          = ((outerPartStates D cert hmst ctx p).image (outerStateEquiv D cert hmst).symm).card :=
            (Finset.card_image_of_injective _ (outerStateEquiv D cert hmst).symm.injective).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ < b := hcard_lt

/-- Ordinary block `B` containing atom part `p`. -/
noncomputable def outerAtomBlock (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) : Fin (outerRadialParams D cert hmst).numBlocks :=
  match (outerStateEquiv D cert hmst).symm
      ((outerPartConstruction D cert hmst ctx).val.representative p) with
  | .ord z => (outerRadialParams D cert hmst).blockOf z
  | _ => (outerRadialParams D cert hmst).blockOf
      ((outerRadialParams D cert hmst).inNativeState ⟨0,G.n_pos⟩)

theorem outerAtomBlock_spec (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    2 ≤ blockSize (outerRadialParams D cert hmst) (outerAtomBlock D cert hmst ctx p hp) ∧
    (∀ u : Fin (outerStateGraph D cert hmst).N, outerPartOf D cert hmst ctx u = p →
      ∃ ou : StateVertex (outerRadialParams D cert hmst),
        (outerStateEquiv D cert hmst).symm u = .ord ou ∧
        (outerRadialParams D cert hmst).blockOf ou = outerAtomBlock D cert hmst ctx p hp) ∧
    (outerPartStates D cert hmst ctx p).card < b := by
  obtain ⟨B,hns,hstates,hcard⟩ := outerAtom_block_exists D cert hmst ctx hp
  have hr : outerPartOf D cert hmst ctx
      ((outerPartConstruction D cert hmst ctx).val.representative p) = p :=
    (outerPartConstruction D cert hmst ctx).val.representative_part p
  obtain ⟨z,hz,hzB⟩ := hstates _ hr
  have hB : outerAtomBlock D cert hmst ctx p hp = B := by
    unfold outerAtomBlock
    rw [hz]
    exact hzB
  rw [hB]
  exact ⟨hns,hstates,hcard⟩

/-- Cutoff `t_B > 0` for atom part `p`. -/
noncomputable def outerAtomCutoff (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) : ℝ :=
  ctx.blkCutoff (outerAtomBlock D cert hmst ctx p hp)

theorem outerAtomCutoff_pos (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    0 < outerAtomCutoff D cert hmst ctx p hp :=
  ctx.blkCutoff_pos _ (outerAtomBlock_spec D cert hmst ctx p hp).1

/-- Group all vertices and internal arcs by the computed numeric part ID. -/
noncomputable def outerPartRecords :
    Comp (MaterializedPartition (outerStateGraph D cert hmst).N
      (outerStateGraph D cert hmst).M (outerNumParts D cert hmst ctx)) :=
  materializePartition (outerStateGraph D cert hmst).src (outerStateGraph D cert hmst).dst
    (outerPartOf D cert hmst ctx)

noncomputable def outerPartVertices (p : Fin (outerNumParts D cert hmst ctx)) :=
  (outerPartRecords D cert hmst ctx).val.vertices p

theorem outerPartVertices_mem (p : Fin (outerNumParts D cert hmst ctx))
    (v : Fin (outerStateGraph D cert hmst).N) :
    v ∈ outerPartVertices D cert hmst ctx p ↔ outerPartOf D cert hmst ctx v = p :=
  materializePartition_mem_vertices _ _ _ p v

theorem outerPartVertices_nodup (p : Fin (outerNumParts D cert hmst ctx)) :
    (outerPartVertices D cert hmst ctx p).Nodup := by
  unfold outerPartVertices outerPartRecords
  rw [materializePartition_vertices]
  exact (List.nodup_finRange _).filter _

noncomputable def outerPartVertexPacking :
    Comp (PartitionVertexPacking (outerPartOf D cert hmst ctx) (outerPartVertices D cert hmst ctx)) :=
  buildPartitionVertexPacking _ _ (outerPartVertices_mem D cert hmst ctx)
    (outerPartVertices_nodup D cert hmst ctx)

/-- Vertex identifiers use a shared packed forward table and stored inverse arrays. -/
noncomputable def outerAtomVertEquiv (p : Fin (outerNumParts D cert hmst ctx)) :
    { u : Fin (outerStateGraph D cert hmst).N // outerPartOf D cert hmst ctx u = p } ≃
      Fin (outerPartStates D cert hmst ctx p).card := by
  let packed := (outerPartVertexPacking D cert hmst ctx).val.partData
    (outerPartVertices_mem D cert hmst ctx) p
  let members : {u : Fin (outerStateGraph D cert hmst).N // outerPartOf D cert hmst ctx u = p} ≃
      {u : Fin (outerStateGraph D cert hmst).N // u ∈ outerPartVertices D cert hmst ctx p} :=
    { toFun := fun u => ⟨u.val,(outerPartVertices_mem D cert hmst ctx p u.val).mpr u.property⟩
      invFun := fun u => ⟨u.val,(outerPartVertices_mem D cert hmst ctx p u.val).mp u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs : packed.inverse.size = (outerPartStates D cert hmst ctx p).card := by
    have hi := congrArg List.length packed.inverse_eq
    simp only [Array.length_toList] at hi
    have he : (outerPartVertices D cert hmst ctx p).toFinset = outerPartStates D cert hmst ctx p := by
      ext u
      simp only [List.mem_toFinset,outerPartVertices_mem,mem_outerPartStates_iff]
    rw [←he,List.toFinset_card_of_nodup (outerPartVertices_nodup D cert hmst ctx p)]
    exact hi
  exact members.trans ((packed.equivSubtype (outerPartVertices_nodup D cert hmst ctx p)).trans
    (finCongr hs))

attribute [irreducible] outerAtomVertEquiv

/-- Internal arcs of `outerStateGraph` with both endpoints in atom `p` (distinct endpoints). -/
noncomputable def outerAtomArcList (p : Fin (outerNumParts D cert hmst ctx)) :
    List (Fin (outerStateGraph D cert hmst).M) :=
  (outerPartRecords D cert hmst ctx).val.arcs p

theorem outerAtomArcList_eq_filter (p : Fin (outerNumParts D cert hmst ctx)) :
    outerAtomArcList D cert hmst ctx p =
      (List.finRange (outerStateGraph D cert hmst).M).filter (fun e =>
        decide (outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).src e) = p ∧
          outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).dst e) = p ∧
          (outerStateGraph D cert hmst).src e ≠ (outerStateGraph D cert hmst).dst e)) :=
  materializePartition_arcs _ _ _ p

theorem outerAtomArcList_nodup (p : Fin (outerNumParts D cert hmst ctx)) :
    (outerAtomArcList D cert hmst ctx p).Nodup := by
  rw [outerAtomArcList_eq_filter]
  exact (List.nodup_finRange _).filter _

theorem mem_outerAtomArcList_iff (p : Fin (outerNumParts D cert hmst ctx))
    (e : Fin (outerStateGraph D cert hmst).M) :
    e ∈ outerAtomArcList D cert hmst ctx p ↔
      outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).src e) = p ∧
      outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).dst e) = p ∧
      (outerStateGraph D cert hmst).src e ≠ (outerStateGraph D cert hmst).dst e :=
  materializePartition_mem_arcs _ _ _ p e

/-- Internal undirected positive-weighted multigraph of atom part `p`, containing ALL
non-self-loop arcs of `outerStateGraph` with both endpoints in `p` (every such arc is an
intrastate arc, hence positive-weighted and bidirectional!). Defined directly as a structure
so `.n`, `.m`, `.u`, `.v`, `.w` reduce immediately without unfolding proofs. -/
noncomputable def outerAtomMultigraph (p : Fin (outerNumParts D cert hmst ctx)) : Multigraph :=
  { n := (outerPartStates D cert hmst ctx p).card
    m := (outerAtomArcList D cert hmst ctx p).length
    u := fun i => outerAtomVertEquiv D cert hmst ctx p
      ⟨(outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
       ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).1⟩
    v := fun i => outerAtomVertEquiv D cert hmst ctx p
      ⟨(outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
       ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).2.1⟩
    w := fun i => (outerStateGraph D cert hmst).len ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)
    w_nonneg := fun i => (outerStateGraph D cert hmst).len_nonneg _
    adj := (buildIncidences
      (fun i => outerAtomVertEquiv D cert hmst ctx p
      ⟨(outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
       ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).1⟩)
      (fun i => outerAtomVertEquiv D cert hmst ctx p
      ⟨(outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt),
       ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).2.1⟩)
      (List.finRange (outerAtomArcList D cert hmst ctx p).length)).val
    adj_mem := fun _ _ => by simp [buildIncidences_val]
    adj_nodup := fun _ => by
      rw [buildIncidences_val]
      exact (List.nodup_finRange _).filter _
    adj_sum_len := by
      simp_rw [buildIncidences_val]
      let al := outerAtomArcList D cert hmst ctx p
      let nP := (outerPartStates D cert hmst ctx p).card
      let uFn : Fin al.length → Fin nP := fun i => outerAtomVertEquiv D cert hmst ctx p
        ⟨(outerStateGraph D cert hmst).src (al[i]'i.isLt),
         ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).1⟩
      let vFn : Fin al.length → Fin nP := fun i => outerAtomVertEquiv D cert hmst ctx p
        ⟨(outerStateGraph D cert hmst).dst (al[i]'i.isLt),
         ((mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)).2.1⟩
      have hcount : ∀ x : Fin nP,
          ((List.finRange al.length).filter fun i => decide (uFn i = x ∨ vFn i = x)).length =
          ∑ i : Fin al.length, if uFn i = x ∨ vFn i = x then 1 else 0 := by
        intro x
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        rw [show ((List.finRange _).filter _).toFinset =
          Finset.univ.filter (fun i : Fin al.length => uFn i = x ∨ vFn i = x) by ext i; simp]
        rw [Finset.card_filter]
      change ∑ x : Fin nP, ((List.finRange al.length).filter fun i => decide (uFn i = x ∨ vFn i = x)).length ≤ _
      simp_rw [hcount]; rw [Finset.sum_comm]
      calc _ ≤ ∑ _i : Fin al.length, 2 := by
            apply Finset.sum_le_sum; intro i _
            calc _ ≤ ∑ x : Fin nP, ((if uFn i = x then 1 else 0) + (if vFn i = x then 1 else 0)) := by
                  apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
              _ = 2 := by rw [Finset.sum_add_distrib]; simp [Finset.sum_ite_eq]
        _ = 2 * al.length := by simp [mul_comm] }

theorem outerAtomMultigraph_w_pos (p : Fin (outerNumParts D cert hmst ctx))
    (i : Fin (outerAtomMultigraph D cert hmst ctx p).m) :
    0 < (outerAtomMultigraph D cert hmst ctx p).w i := by
  have hmem := (mem_outerAtomArcList_iff D cert hmst ctx p _).mp (List.getElem_mem i.isLt)
  have hsp : SameOuterPart D cert hmst ctx
      ((outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt))
      ((outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)) :=
    (outerPartOf_eq_iff D cert hmst ctx _ _).mp (hmem.1.trans hmem.2.1.symm)
  obtain ⟨_, _, _, j, _, _, _, _, _, _, hlen⟩ :=
    sameOuterPart_internal_arc_isIntrastate D cert hmst ctx hmem.2.2 hsp
  change 0 < (outerStateGraph D cert hmst).len ((outerAtomArcList D cert hmst ctx p)[i.val]'i.isLt)
  rw [hlen]; exact (outerPrunedGraph D cert hmst).w_pos j

theorem outerAtomMultigraph_connected (p : Fin (outerNumParts D cert hmst ctx)) :
    ∀ x y : Fin (outerAtomMultigraph D cert hmst ctx p).n,
      (outerAtomMultigraph D cert hmst ctx p).Reachable x y := by
  intro x y
  let M_atom := outerAtomMultigraph D cert hmst ctx p
  let eqP := outerAtomVertEquiv D cert hmst ctx p
  let DS := outerStateGraph D cert hmst
  let al := outerAtomArcList D cert hmst ctx p
  let ux := (eqP.symm x).1
  let uy := (eqP.symm y).1
  have hux : outerPartOf D cert hmst ctx ux = p := (eqP.symm x).2
  have huy : outerPartOf D cert hmst ctx uy = p := (eqP.symm y).2
  have hsp : SameOuterPart D cert hmst ctx ux uy := (outerPartOf_eq_iff D cert hmst ctx _ _).mp (hux.trans huy.symm)
  rcases hsp with hxy | ⟨B, ox, oy, hns, hox, hoy, hxB, hyB, hconnJ⟩
  · have : x = y := by apply eqP.symm.injective; exact Subtype.ext hxy
    subst this; exact M_atom.reachable_refl x
  · have hgen : ∀ v : OuterJoinVertex D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) (.inl (.ord ox)) v →
        ∃ (ov : StateVertex (outerRadialParams D cert hmst))
          (hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ov)) = p),
          v = .inl (.ord ov) ∧
          M_atom.Reachable x (eqP ⟨outerStateEquiv D cert hmst (.ord ov), hv_p⟩) := by
      intro v hv
      induction hv with
      | refl =>
        have hux_eq : outerStateEquiv D cert hmst (.ord ox) = ux := by
          rw [← hox]; exact (outerStateEquiv D cert hmst).apply_symm_apply ux
        have hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ox)) = p := by
          rw [hux_eq]; exact hux
        refine ⟨ox, hv_p, rfl, ?_⟩
        have hx_eq : eqP ⟨outerStateEquiv D cert hmst (.ord ox), hv_p⟩ = x := by
          apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hux_eq
        rw [hx_eq]; exact M_atom.reachable_refl x
      | @tail a c hpre hstep ih =>
        obtain ⟨oa, hoa_p, rfl, hreach_a⟩ := ih
        have hoaB : (outerRadialParams D cert hmst).blockOf oa = B := by
          obtain ⟨oa', h1, h2⟩ := outerJoinConnected_block_isol D cert hmst
            (fun z hzB th hth => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hzB hth)
            hxB hpre
          cases h1; exact h2
        cases c with
        | inr q =>
          obtain ⟨_, th, hth, hlt⟩ := hstep
          exact absurd hlt (outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hoaB hth)
        | inl zc =>
          cases zc with
          | treeIn _ => simp [OuterJoinEdge] at hstep
          | treeOut _ => simp [OuterJoinEdge] at hstep
          | ord oc =>
            obtain ⟨w, hbm, hw_lt⟩ := hstep
            obtain ⟨j, harc_j, hw_j⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hbm
            have hocB : (outerRadialParams D cert hmst).blockOf oc = B :=
              (((outerRadialParams D cert hmst).blockOf_eq_iff oa oc).mpr
                (Relation.ReflTransGen.single ⟨j, harc_j⟩)).symm.trans hoaB
            have hpre' : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) (.ord oc) :=
              Relation.ReflTransGen.tail hpre ⟨w, hbm, hw_lt⟩
            have hoc_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord oc)) = p := by
              have hsp_ac : SameOuterPart D cert hmst ctx ux (outerStateEquiv D cert hmst (.ord oc)) :=
                Or.inr ⟨B, ox, oc, hns, hox, by rw [Equiv.symm_apply_apply], hxB, hocB, hpre'⟩
              exact ((outerPartOf_eq_iff D cert hmst ctx _ _).mpr hsp_ac).symm.trans hux
            by_cases hsame_ac : oa = oc
            · subst hsame_ac; exact ⟨oa, hoa_p, rfl, hreach_a⟩
            · have haug : AugHasArc D cert hmst (.ord oa) (.ord oc) (.ord (.intrastate j)) :=
                ⟨oa, oc, rfl, rfl, harc_j⟩
              have hmem_al : (AugState.ord oa, AugState.ord oc, AugArcKind.ord (.intrastate j)) ∈
                  outerArcList D cert hmst :=
                (mem_outerArcList_iff D cert hmst _ _ _).mpr haug
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_al
              let e_ds : Fin DS.M := ⟨idx, hidx_lt⟩
              have he_src : DS.src e_ds = outerStateEquiv D cert hmst (.ord oa) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).1 = _
                rw [hidx_eq]
              have he_dst : DS.dst e_ds = outerStateEquiv D cert hmst (.ord oc) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).2.1 = _
                rw [hidx_eq]
              have he_ne : DS.src e_ds ≠ DS.dst e_ds := by
                rw [he_src, he_dst]; intro h; exact hsame_ac (AugState.ord.inj ((outerStateEquiv D cert hmst).injective h))
              have he_mem : e_ds ∈ al := (mem_outerAtomArcList_iff D cert hmst ctx p e_ds).mpr
                ⟨by rw [he_src]; exact hoa_p, by rw [he_dst]; exact hoc_p, he_ne⟩
              obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem he_mem
              have hstep_m : M_atom.EdgeStep
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oa), hoa_p⟩)
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oc), hoc_p⟩) ⟨k, hk_lt⟩ := by
                left; constructor
                · change eqP ⟨DS.src (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.src (al[k]'hk_lt) = _; rw [hk_eq, he_src])
                · change eqP ⟨DS.dst (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.dst (al[k]'hk_lt) = _; rw [hk_eq, he_dst])
              exact ⟨oc, hoc_p, rfl, M_atom.reachable_trans hreach_a ⟨.cons ⟨k, hk_lt⟩ hstep_m (.nil _)⟩⟩
    obtain ⟨ov, hv_p, hov_eq, hreach⟩ := hgen (.inl (.ord oy)) hconnJ
    cases hov_eq
    have huy_eq : outerStateEquiv D cert hmst (.ord oy) = uy := by
      rw [← hoy]; exact (outerStateEquiv D cert hmst).apply_symm_apply uy
    have hy_eq : eqP ⟨outerStateEquiv D cert hmst (.ord oy), hv_p⟩ = y := by
      apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext huy_eq
    rwa [hy_eq] at hreach

noncomputable def outerAtomGraph (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) : PosGraph :=
  { toMultigraph := outerAtomMultigraph D cert hmst ctx p
    n_pos := by
      have h2 : 2 ≤ (outerPartStates D cert hmst ctx p).card := by simpa [outerIsAtom] using hp
      change 1 ≤ (outerPartStates D cert hmst ctx p).card; omega
    w_pos := outerAtomMultigraph_w_pos D cert hmst ctx p
    connected := outerAtomMultigraph_connected D cert hmst ctx p }

set_option maxHeartbeats 800000 in
/-- Every edge of the MST of `outerAtomGraph` has weight strictly less than `outerAtomCutoff`. -/
theorem outerAtom_mst_lt_cutoff (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    let GA := outerAtomGraph D cert hmst ctx p hp
    let mstA : SpanningTree GA.toMultigraph := (buildMST GA.toMultigraph GA.connected GA.n_pos).val
    ∀ e ∈ mstA.edges, GA.w e < outerAtomCutoff D cert hmst ctx p hp := by
  classical
  intro GA mstA
  let eqP := outerAtomVertEquiv D cert hmst ctx p
  let DS := outerStateGraph D cert hmst
  let al := outerAtomArcList D cert hmst ctx p
  let B := outerAtomBlock D cert hmst ctx p hp
  have hBspec := outerAtomBlock_spec D cert hmst ctx p hp
  have hcut_pos : 0 < outerAtomCutoff D cert hmst ctx p hp := outerAtomCutoff_pos D cert hmst ctx p hp
  have hmstA : mstA.IsMST :=
    buildMST_isMST GA.toMultigraph GA.connected GA.n_pos
  refine fun e he => by
    let x := GA.u e
    let y := GA.v e
    let ux := (eqP.symm x).1
    let uy := (eqP.symm y).1
    have hux : outerPartOf D cert hmst ctx ux = p := (eqP.symm x).2
    have huy : outerPartOf D cert hmst ctx uy = p := (eqP.symm y).2
    obtain ⟨ox, hox, hoxB⟩ := hBspec.2.1 ux hux
    obtain ⟨oy, hoy, hoyB⟩ := hBspec.2.1 uy huy
    have hsp : SameOuterPart D cert hmst ctx ux uy := (outerPartOf_eq_iff D cert hmst ctx _ _).mp (hux.trans huy.symm)
    have hconnJ : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) (.ord oy) := by
      rcases hsp with hxy | ⟨B', ox', oy', _, hox', hoy', hoxB', _, hc'⟩
      · have : ox = oy := AugState.ord.inj (hox.symm.trans (by rw [hxy]; exact hoy))
        subst this; exact Relation.ReflTransGen.refl
      · have heq1 : ox = ox' := AugState.ord.inj (hox.symm.trans hox')
        have heq2 : oy = oy' := AugState.ord.inj (hoy.symm.trans hoy')
        subst heq1; subst heq2
        have hBeq : B = B' := hoxB.symm.trans hoxB'
        subst hBeq; exact hc'
    -- Lift `hconnJ` into a walk in `GA` with `maxEdge < ctx.blkCutoff B`!
    have hgen : ∀ v : OuterJoinVertex D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) (.inl (.ord ox)) v →
        ∃ (ov : StateVertex (outerRadialParams D cert hmst))
          (hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ov)) = p)
          (w : GA.toMultigraph.Walk x (eqP ⟨outerStateEquiv D cert hmst (.ord ov), hv_p⟩)),
          v = .inl (.ord ov) ∧ w.maxEdge < ctx.blkCutoff B := by
      intro v hv
      induction hv with
      | refl =>
        have hux_eq : outerStateEquiv D cert hmst (.ord ox) = ux := by
          rw [← hox]; exact (outerStateEquiv D cert hmst).apply_symm_apply ux
        have hv_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord ox)) = p := by rw [hux_eq]; exact hux
        have hx_eq : eqP ⟨outerStateEquiv D cert hmst (.ord ox), hv_p⟩ = x := by
          apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext hux_eq
        have hnil_ex : ∀ {a b : Fin GA.n}, a = b →
            ∃ w : GA.toMultigraph.Walk a b, w.maxEdge < ctx.blkCutoff B := by
          rintro a _ rfl; exact ⟨.nil a, hcut_pos⟩
        obtain ⟨w0, hw0⟩ := hnil_ex (a := x) (b := eqP ⟨outerStateEquiv D cert hmst (.ord ox), hv_p⟩) hx_eq.symm
        exact ⟨ox, hv_p, w0, rfl, hw0⟩
      | @tail a c hpre hstep ih =>
        obtain ⟨oa, hoa_p, wpre, rfl, hwpre⟩ := ih
        have hoaB : (outerRadialParams D cert hmst).blockOf oa = B := by
          obtain ⟨oa', h1, h2⟩ := outerJoinConnected_block_isol D cert hmst
            (fun z hzB th hth => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hzB hth)
            hoxB hpre
          cases h1; exact h2
        cases c with
        | inr q =>
          obtain ⟨_, th, hth, hlt⟩ := hstep
          exact absurd hlt (outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hoaB hth)
        | inl zc =>
          cases zc with
          | treeIn _ => simp [OuterJoinEdge] at hstep
          | treeOut _ => simp [OuterJoinEdge] at hstep
          | ord oc =>
            obtain ⟨w, hbm, hw_lt⟩ := hstep
            obtain ⟨j, harc_j, hw_j⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hbm
            have hocB : (outerRadialParams D cert hmst).blockOf oc = B :=
              (((outerRadialParams D cert hmst).blockOf_eq_iff oa oc).mpr
                (Relation.ReflTransGen.single ⟨j, harc_j⟩)).symm.trans hoaB
            have hpre' : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord ox) (.ord oc) :=
              Relation.ReflTransGen.tail hpre ⟨w, hbm, hw_lt⟩
            have hoc_p : outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (.ord oc)) = p := by
              have hsp_ac : SameOuterPart D cert hmst ctx ux (outerStateEquiv D cert hmst (.ord oc)) :=
                Or.inr ⟨B, ox, oc, hBspec.1, hox, by rw [Equiv.symm_apply_apply], hoxB, hocB, hpre'⟩
              exact ((outerPartOf_eq_iff D cert hmst ctx _ _).mpr hsp_ac).symm.trans hux
            by_cases hsame_ac : oa = oc
            · subst hsame_ac; exact ⟨oa, hoa_p, wpre, rfl, hwpre⟩
            · have haug : AugHasArc D cert hmst (.ord oa) (.ord oc) (.ord (.intrastate j)) :=
                ⟨oa, oc, rfl, rfl, harc_j⟩
              have hmem_al : (AugState.ord oa, AugState.ord oc, AugArcKind.ord (.intrastate j)) ∈
                  outerArcList D cert hmst :=
                (mem_outerArcList_iff D cert hmst _ _ _).mpr haug
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_al
              let e_ds : Fin DS.M := ⟨idx, hidx_lt⟩
              have he_src : DS.src e_ds = outerStateEquiv D cert hmst (.ord oa) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).1 = _; rw [hidx_eq]
              have he_dst : DS.dst e_ds = outerStateEquiv D cert hmst (.ord oc) := by
                change outerStateEquiv D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).2.1 = _; rw [hidx_eq]
              have he_len : DS.len e_ds = w := by
                rw [← hw_j]
                change augArcLen D cert hmst ((outerArcList D cert hmst)[idx]'hidx_lt).2.2 = _
                rw [hidx_eq]; rfl
              have he_ne : DS.src e_ds ≠ DS.dst e_ds := by
                rw [he_src, he_dst]; intro h; exact hsame_ac (AugState.ord.inj ((outerStateEquiv D cert hmst).injective h))
              have he_mem : e_ds ∈ al := (mem_outerAtomArcList_iff D cert hmst ctx p e_ds).mpr
                ⟨by rw [he_src]; exact hoa_p, by rw [he_dst]; exact hoc_p, he_ne⟩
              obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem he_mem
              have hstep_m : GA.toMultigraph.EdgeStep
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oa), hoa_p⟩)
                  (eqP ⟨outerStateEquiv D cert hmst (.ord oc), hoc_p⟩) ⟨k, hk_lt⟩ := by
                left; constructor
                · change eqP ⟨DS.src (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.src (al[k]'hk_lt) = _; rw [hk_eq, he_src])
                · change eqP ⟨DS.dst (al[k]'hk_lt), _⟩ = _; congr 1
                  exact Subtype.ext (by change DS.dst (al[k]'hk_lt) = _; rw [hk_eq, he_dst])
              have hwk : GA.w ⟨k, hk_lt⟩ = w := by
                change DS.len (al[k]'hk_lt) = w; rw [hk_eq, he_len]
              refine ⟨oc, hoc_p, wpre.append (.cons ⟨k, hk_lt⟩ hstep_m (.nil _)), rfl, ?_⟩
              rw [walk_maxEdge_append wpre (.cons ⟨k, hk_lt⟩ hstep_m (.nil _))]
              refine max_lt hwpre ?_
              simp only [Multigraph.Walk.maxEdge, hwk]
              exact max_lt hw_lt hcut_pos
    obtain ⟨ov, hv_p, wxy, hov_eq, hwxy⟩ := hgen (.inl (.ord oy)) hconnJ
    cases hov_eq
    have huy_eq : outerStateEquiv D cert hmst (.ord oy) = uy := by
      rw [← hoy]; exact (outerStateEquiv D cert hmst).apply_symm_apply uy
    have hy_eq : eqP ⟨outerStateEquiv D cert hmst (.ord oy), hv_p⟩ = y := by
      apply eqP.symm.injective; rw [Equiv.symm_apply_apply]; exact Subtype.ext huy_eq
    have hbt_le : b_T mstA x y ≤ wxy.maxEdge := by
      have hcast : ∀ {a b : Fin GA.n} (hab : a = b) (w : GA.toMultigraph.Walk x a),
          b_T mstA x b ≤ w.maxEdge := by
        rintro a _ rfl w; exact mst_bottleneck_le hmstA w
      exact hcast hy_eq wxy
    have hwe_le : GA.w e ≤ b_T mstA x y := by
      have hmem_e : e ∈ (treePath mstA x y).edgeList := by
        have hsep : CrossesCut GA.toMultigraph (fundamentalCut mstA e) e :=
          Or.inl ⟨u_mem_fundamentalCut mstA e, v_notMem_fundamentalCut mstA he⟩
        exact (mem_treePath_edgeList_iff_separates mstA he x y).mpr hsep
      exact walk_w_le_maxEdge_of_mem_edgeList (treePath mstA x y) hmem_e
    exact lt_of_le_of_lt (hwe_le.trans hbt_le) hwxy

/-- Every atom part `p` (`outerIsAtom p = true`) forms a `ReplaceableAtom G.toMultigraph (outerAtomCutoff p hp)`
whose MST has every edge `< outerAtomCutoff p hp < 2 * outerAtomCutoff p hp`! -/
noncomputable def outerAtom (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    ReplaceableAtom G.toMultigraph (outerAtomCutoff D cert hmst ctx p hp) :=
  { c_pos := outerAtomCutoff_pos D cert hmst ctx p hp
    graph := outerAtomGraph D cert hmst ctx p hp
    proj := fun x => (outerStateGraph D cert hmst).proj ((outerAtomVertEquiv D cert hmst ctx p).symm x).1
    edge_feasible := fun i => by
      have h1 : (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm ((outerAtomGraph D cert hmst ctx p hp).u i)).1 =
          (outerStateGraph D cert hmst).proj
          ((outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)) := by
        change (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm (outerAtomVertEquiv D cert hmst ctx p
            ⟨(outerStateGraph D cert hmst).src ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt), _⟩)).1 = _
        rw [Equiv.symm_apply_apply]
      have h2 : (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm ((outerAtomGraph D cert hmst ctx p hp).v i)).1 =
          (outerStateGraph D cert hmst).proj
          ((outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)) := by
        change (outerStateGraph D cert hmst).proj
          ((outerAtomVertEquiv D cert hmst ctx p).symm (outerAtomVertEquiv D cert hmst ctx p
            ⟨(outerStateGraph D cert hmst).dst ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt), _⟩)).1 = _
        rw [Equiv.symm_apply_apply]
      rw [h1, h2]
      exact (outerStateGraph D cert hmst).arc_feasible ((outerAtomArcList D cert hmst ctx p)[i]'i.isLt)
    spanTree := (buildMST (outerAtomGraph D cert hmst ctx p hp).toMultigraph
      (outerAtomGraph D cert hmst ctx p hp).connected (outerAtomGraph D cert hmst ctx p hp).n_pos).val
    spanTree_lt_two_c := fun e he => by
      have hlt := outerAtom_mst_lt_cutoff D cert hmst ctx p hp e he
      have hpos := outerAtomCutoff_pos D cert hmst ctx p hp
      linarith }

theorem outerAtom_internal_arc_ge (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true)
    (e : Fin (outerStateGraph D cert hmst).M)
    (hs : outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).src e) = p)
    (hd : outerPartOf D cert hmst ctx ((outerStateGraph D cert hmst).dst e) = p) :
    (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist
      (outerAtomVertEquiv D cert hmst ctx p ⟨(outerStateGraph D cert hmst).src e, hs⟩)
      (outerAtomVertEquiv D cert hmst ctx p ⟨(outerStateGraph D cert hmst).dst e, hd⟩) ≤
      ((outerStateGraph D cert hmst).len e : WithTop ℝ) := by
  let DS := outerStateGraph D cert hmst
  let eqP := outerAtomVertEquiv D cert hmst ctx p
  by_cases hself : DS.src e = DS.dst e
  · have hsub : (⟨DS.src e, hs⟩ : { u // outerPartOf D cert hmst ctx u = p }) = ⟨DS.dst e, hd⟩ :=
      Subtype.ext hself
    have hdist0 : (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist
        (eqP ⟨DS.dst e, hd⟩) (eqP ⟨DS.dst e, hd⟩) = 0 :=
      Multigraph.dist_self _ _
    change (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist
      (eqP ⟨DS.src e, hs⟩) (eqP ⟨DS.dst e, hd⟩) ≤ _
    rw [hsub, hdist0]
    exact WithTop.coe_le_coe.mpr (DS.len_nonneg e)
  · have hmem : e ∈ outerAtomArcList D cert hmst ctx p :=
      (mem_outerAtomArcList_iff D cert hmst ctx p e).mpr ⟨hs, hd, hself⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
    have hstep : (outerAtom D cert hmst ctx p hp).graph.toMultigraph.EdgeStep
        (eqP ⟨DS.src e, hs⟩) (eqP ⟨DS.dst e, hd⟩) ⟨k, hk_lt⟩ := by
      left; constructor
      · change eqP ⟨DS.src ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt), _⟩ = _
        congr 1; exact Subtype.ext (by change DS.src ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt) = _; rw [hk_eq])
      · change eqP ⟨DS.dst ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt), _⟩ = _
        congr 1; exact Subtype.ext (by change DS.dst ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt) = _; rw [hk_eq])
    have hw : (outerAtom D cert hmst ctx p hp).graph.w ⟨k, hk_lt⟩ = DS.len e := by
      change DS.len ((outerAtomArcList D cert hmst ctx p)[k]'hk_lt) = DS.len e
      rw [hk_eq]
    have hle := (outerAtom D cert hmst ctx p hp).graph.toMultigraph.dist_le_walk
      (.cons ⟨k, hk_lt⟩ hstep (.nil _))
    simpa [Multigraph.Walk.len, hw] using hle

theorem outerAtom_edges_sum_le :
    (∑ p : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true },
      (outerAtom D cert hmst ctx p.1 p.2).graph.m) ≤ (outerStateGraph D cert hmst).M := by
  let DS := outerStateGraph D cert hmst
  have hterm : ∀ p : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true },
      (outerAtom D cert hmst ctx p.1 p.2).graph.m =
        ∑ e : Fin DS.M,
          if outerPartOf D cert hmst ctx (DS.src e) = p.1 ∧
             outerPartOf D cert hmst ctx (DS.dst e) = p.1 ∧
             DS.src e ≠ DS.dst e then 1 else 0 := by
    intro p
    change (outerAtomArcList D cert hmst ctx p.1).length = _
    rw [← List.toFinset_card_of_nodup (outerAtomArcList_nodup D cert hmst ctx p.1)]
    rw [show (outerAtomArcList D cert hmst ctx p.1).toFinset =
      Finset.univ.filter (fun e : Fin DS.M =>
        outerPartOf D cert hmst ctx (DS.src e) = p.1 ∧
        outerPartOf D cert hmst ctx (DS.dst e) = p.1 ∧
        DS.src e ≠ DS.dst e) by
      ext e; simp [mem_outerAtomArcList_iff, DS]]
    rw [Finset.card_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _e : Fin DS.M, 1 := by
        apply Finset.sum_le_sum; intro e _
        calc _ ≤ ∑ p : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true },
                if outerPartOf D cert hmst ctx (DS.src e) = p.1 then 1 else 0 := by
              apply Finset.sum_le_sum; intro p _; split_ifs <;> omega
          _ ≤ 1 := by
              by_cases hex : outerIsAtom D cert hmst ctx (outerPartOf D cert hmst ctx (DS.src e)) = true
              · let pe : { p : Fin (outerNumParts D cert hmst ctx) // outerIsAtom D cert hmst ctx p = true } :=
                  ⟨outerPartOf D cert hmst ctx (DS.src e), hex⟩
                have hsingle : ∀ p : { p // outerIsAtom D cert hmst ctx p = true },
                    (if outerPartOf D cert hmst ctx (DS.src e) = p.1 then 1 else 0) =
                    (if p = pe then 1 else 0) := fun p => by
                  split_ifs with h1 h2 h2
                  · rfl
                  · exact absurd (Subtype.ext h1.symm) h2
                  · exact absurd (congrArg Subtype.val h2).symm h1
                  · rfl
                simp_rw [hsingle]; simp [Finset.sum_ite_eq']
              · have hzero : ∀ p : { p // outerIsAtom D cert hmst ctx p = true },
                    (if outerPartOf D cert hmst ctx (DS.src e) = p.1 then 1 else 0) = 0 := fun p => by
                  split_ifs with h1
                  · exfalso; rw [h1] at hex; exact hex p.2
                  · rfl
                simp_rw [hzero]; simp
    _ = DS.M := by simp

end OuterPartAtoms

/-! ## Section 3: Active States and Join-Path Classification -/

section OuterJoinClassify

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
  (ctx : OuterGridCtx D cert hmst)

/-- Predicate that an augmented outer state `z` is globally active at threshold `W`:
either its attachment `augTheta z < W`, or it belongs to an aligned block `B` with `ctx.blkCutoff B < W`. -/
def IsOuterGlobActive (W : ℝ) (z : AugState D cert hmst) : Prop :=
  augTheta D cert hmst z < (W : WithTop ℝ) ∨
  ∃ oz : StateVertex (outerRadialParams D cert hmst),
    z = .ord oz ∧
    ctx.blkAligned ((outerRadialParams D cert hmst).blockOf oz) ∧
    ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf oz) < W

theorem not_outerGlobActive_in_block {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    {W : ℝ} {z : StateVertex (outerRadialParams D cert hmst)}
    (hz : (outerRadialParams D cert hmst).blockOf z = B)
    (hW : (ctx.blkAligned B → W ≤ ctx.blkCutoff B) ∧
          (¬ ctx.blkAligned B → ∀ th : ℝ, augTheta D cert hmst (.ord z) = (th : WithTop ℝ) → W ≤ th)) :
    ¬ IsOuterGlobActive D cert hmst ctx W (.ord z) := by
  intro hact
  rcases hact with hth_lt | ⟨oz, heq, hAl, hcut_lt⟩
  · obtain ⟨th, hth⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_trans hth_lt (WithTop.coe_lt_top _)))
    have hth_lt' := WithTop.coe_lt_coe.mp (hth ▸ hth_lt)
    by_cases hAl : ctx.blkAligned B
    · have hno := outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hz hth.symm
      have := hW.1 hAl; linarith
    · linarith [hW.2 hAl th hth.symm]
  · cases heq; rw [hz] at hAl hcut_lt; linarith [hW.1 hAl]

/-- Key overlap lemma: if ordinary state `z0 ∈ B` (`2 ≤ blockSize P B`) is connected under
`OuterJoinConnected (· < 2 * base k)` to a state `zact` satisfying `IsOuterGlobActive (2 * base k) zact`,
then `ctx.blkCutoff B ≤ base k`, and if `¬ ctx.blkAligned B`, then `ctx.blkHasAtt B` and
`∀ r, ctx.sepUpper B r < base k`. -/
theorem outer_active_overlap_block_bound {B : Fin (outerRadialParams D cert hmst).numBlocks}
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    {k : Fin ctx.globGrid.len}
    {z0 : StateVertex (outerRadialParams D cert hmst)}
    {zact : AugState D cert hmst}
    (hz0 : (outerRadialParams D cert hmst).blockOf z0 = B)
    (hconn : OuterJoinConnected D cert hmst (· < 2 * ctx.globGrid.base k) (.ord z0) zact)
    (hact : IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) zact) :
    ctx.blkCutoff B ≤ ctx.globGrid.base k ∧
    (¬ ctx.blkAligned B → ctx.blkHasAtt B ∧ ∀ r, ctx.sepUpper B r < ctx.globGrid.base k) := by
  by_cases hAl : ctx.blkAligned B
  · refine ⟨?_, fun hna => absurd hAl hna⟩
    obtain ⟨kB, hcut_eq, _⟩ := ctx.blkCutoff_aligned B hAl
    rw [hcut_eq]
    by_contra hlt_k; push Not at hlt_k
    have hk_lt : k.val < kB.val := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [show k = kB from Fin.ext heq.symm] at hlt_k; exact lt_irrefl _ hlt_k
      · linarith [ctx.globGrid.base_strictMono hgt, ctx.globGrid.base_pos kB]
    have h2k_le : 2 * ctx.globGrid.base k ≤ ctx.blkCutoff B := by
      rw [hcut_eq]; exact ctx.globGrid.base_strictMono hk_lt
    obtain ⟨oz, rfl, hozB⟩ := outerJoinConnected_block_isol D cert hmst
      (fun w hwB th hth hlt => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hwB hth (lt_of_lt_of_le hlt h2k_le))
      hz0 hconn
    exact not_outerGlobActive_in_block D cert hmst ctx hns hozB
      ⟨fun _ => h2k_le, fun hna => absurd hAl hna⟩ hact
  · have hAtt : ctx.blkHasAtt B := by
      by_contra hno
      obtain ⟨oz, rfl, hozB⟩ := outerJoinConnected_block_isol D cert hmst
        (fun w hwB th hth _ => hno ((ctx.blkHasAtt_iff B).mpr ⟨w, hwB, by rw [hth]; exact WithTop.coe_lt_top _⟩))
        hz0 hconn
      exact not_outerGlobActive_in_block D cert hmst ctx hns hozB
        ⟨fun h => absurd h hAl, fun _ th hth =>
          absurd ((ctx.blkHasAtt_iff B).mpr ⟨oz, hozB, by rw [hth]; exact WithTop.coe_lt_top _⟩) hno⟩ hact
    obtain ⟨thU, aU, kStar, _, _, hsc_lt, hth_const, _, hsep_eq, hkS1, _, ha_lt⟩ :=
      ctx.unaligned_spec B hns hAl hAtt
    have hkStar_le : kStar.val ≤ k.val := by
      by_contra hgt; push Not at hgt
      have h2k_le := ctx.globGrid.base_strictMono hgt
      obtain ⟨oz, rfl, hozB⟩ := outerJoinConnected_block_isol D cert hmst
        (fun w hwB th hth hlt => by
          have := WithTop.coe_injective (hth.symm.trans (hth_const w hwB)); linarith)
        hz0 hconn
      exact not_outerGlobActive_in_block D cert hmst ctx hns hozB
        ⟨fun h => absurd h hAl, fun _ th hth => by
          have := WithTop.coe_injective (hth.symm.trans (hth_const oz hozB)); linarith⟩ hact
    have hbase_le : ctx.globGrid.base kStar ≤ ctx.globGrid.base k := by
      rcases eq_or_lt_of_le hkStar_le with heq | hlt
      · rw [show kStar = k from Fin.ext heq]
      · linarith [ctx.globGrid.base_strictMono hlt, ctx.globGrid.base_pos kStar]
    have hcut_eq := ctx.blkCutoff_notAligned B hAl
    refine ⟨by linarith, fun _ => ⟨hAtt, fun r => ?_⟩⟩
    rw [hsep_eq r]
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le ha_lt hbase_le)

def IsBlockMSTWeight {G : PosGraph} (P : RadialParams G) (B : Fin P.numBlocks) (w : ℝ) : Prop :=
  ∃ e ∈ (blockMST P B).edges, (blockMultigraph P B).w e = w

theorem blockSize_ge_two_of_mem_blockMST {G : PosGraph} (P : RadialParams G)
    (B : Fin P.numBlocks) (e : Fin (blockMultigraph P B).m) (he : e ∈ (blockMST P B).edges) :
    2 ≤ blockSize P B := by
  have hcard := (blockMST P B).card_edges (blockSize_pos P B)
  have hpos_e : 1 ≤ (blockMST P B).edges.card := Finset.card_pos.mpr ⟨e, he⟩
  change (blockMST P B).edges.card + 1 = blockSize P B at hcard
  omega

theorem outerJoinEdge_inl_inr (leP : ℝ → Prop) (z : AugState D cert hmst) (p : D.A) :
    OuterJoinEdge D cert hmst leP (.inl z) (.inr p) ↔
      D.owner (augPhys D cert hmst z) = p.1 ∧ ∃ th : ℝ, augTheta D cert hmst z = (th : WithTop ℝ) ∧ leP th := by
  cases z <;> rfl

theorem isBlockMSTEdge_to_weight {G : PosGraph} (P : RadialParams G)
    {y1 y2 : StateVertex P} {w : ℝ} (hbm : IsBlockMSTEdge P y1 y2 w) :
    P.blockOf y2 = P.blockOf y1 ∧ 0 < w ∧ IsBlockMSTWeight P (P.blockOf y1) w := by
  obtain ⟨B, e, he, hw, hor⟩ := hbm
  have hB1 : P.blockOf y1 = B := by
    rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> exact (blockStateEquiv P B _).2
  have hB2 : P.blockOf y2 = B := by
    rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> exact (blockStateEquiv P B _).2
  have hwpos : 0 < w := by
    rw [← hw]
    obtain ⟨j, _, hwj⟩ := hasArc_of_isBlockMSTEdge P ⟨B, e, he, rfl, Or.inl ⟨rfl, rfl⟩⟩
    rw [← hwj]; exact G.w_pos j
  subst hB1; exact ⟨hB2, hwpos, e, he, hw⟩

set_option maxHeartbeats 800000 in
/-- Classify any `OuterJoinEdge` path starting at `.inl x0` under a downward-closed predicate `leP`
into either an intra-block `blockMST` path (inside one ordinary block) or a global-grid path at
some `k : Fin ctx.globGrid.len` touching an `IsOuterGlobActive` state. -/
theorem outer_join_path_classify {leP : ℝ → Prop}
    (hleP_down : ∀ {a c : ℝ}, a ≤ c → leP c → leP a)
    (x0 : AugState D cert hmst) (v : OuterJoinVertex D cert hmst)
    (hab : Relation.ReflTransGen (OuterJoinEdge D cert hmst leP) (.inl x0) v) :
    (v = .inl x0) ∨
    (∃ (ox oy : StateVertex (outerRadialParams D cert hmst)) (w : ℝ),
      x0 = .ord ox ∧ v = .inl (.ord oy) ∧
      (outerRadialParams D cert hmst).blockOf oy = (outerRadialParams D cert hmst).blockOf ox ∧
      0 < w ∧ leP w ∧
      IsBlockMSTWeight (outerRadialParams D cert hmst) ((outerRadialParams D cert hmst).blockOf ox) w ∧
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (· ≤ w)) (.inl (.ord ox)) (.inl (.ord oy))) ∨
    (∃ (k : Fin ctx.globGrid.len),
      leP (ctx.globGrid.base k) ∧
      Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k)) (.inl x0) v ∧
      (∃ z : AugState D cert hmst,
        Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k)) (.inl x0) (.inl z) ∧
        IsOuterGlobActive D cert hmst ctx (2 * ctx.globGrid.base k) z)) := by
  let hlift := fun {P1 P2 : ℝ → Prop} (h12 : ∀ a, P1 a → P2 a) {a c : OuterJoinVertex D cert hmst}
    (h : Relation.ReflTransGen (OuterJoinEdge D cert hmst P1) a c) =>
      outerJoinConnected_mono D cert hmst h12 h
  have hact_mono : ∀ {W1 W2 : ℝ} {z : AugState D cert hmst}, W1 ≤ W2 →
      IsOuterGlobActive D cert hmst ctx W1 z → IsOuterGlobActive D cert hmst ctx W2 z := by
    intro W1 W2 z h12 h
    rcases h with h1 | ⟨oz, rfl, h1, h2⟩
    · exact Or.inl (lt_of_lt_of_le h1 (WithTop.coe_le_coe.mpr h12))
    · exact Or.inr ⟨oz, rfl, h1, lt_of_lt_of_le h2 h12⟩
  induction hab with
  | refl => exact Or.inl rfl
  | @tail c d _ hcd ih =>
    rcases ih with rfl | ⟨ox, oy, w1, rfl, rfl, hyB, hw1_pos, hw1_le, hbm1, hpath1⟩ | ⟨k1, hk1_le, hpath1, z1, hz1_path, hz1_act⟩
    · cases d with
      | inl y' =>
        cases x0 with
        | treeIn _ => cases y' <;> simp [OuterJoinEdge] at hcd
        | treeOut _ => cases y' <;> simp [OuterJoinEdge] at hcd
        | ord ox =>
          cases y' with
          | treeIn _ => simp [OuterJoinEdge] at hcd
          | treeOut _ => simp [OuterJoinEdge] at hcd
          | ord oy =>
            obtain ⟨w2, hbm, hw2_le⟩ := hcd
            obtain ⟨hyB, hw2_pos, hbm2⟩ := isBlockMSTEdge_to_weight (outerRadialParams D cert hmst) hbm
            exact Or.inr (Or.inl ⟨ox, oy, w2, rfl, rfl, hyB, hw2_pos, hw2_le, hbm2,
              Relation.ReflTransGen.single ⟨w2, hbm, le_refl w2⟩⟩)
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := (outerJoinEdge_inl_inr D cert hmst leP x0 p).mp hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta x0 hth
        exact Or.inr (Or.inr ⟨k, hleP_down hk1 hth_le,
          Relation.ReflTransGen.single ((outerJoinEdge_inl_inr D cert hmst _ x0 p).mpr ⟨hown, th, hth, hk2⟩),
          x0, .refl, Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩)
    · cases d with
      | inl y' =>
        cases y' with
        | treeIn _ => simp [OuterJoinEdge] at hcd
        | treeOut _ => simp [OuterJoinEdge] at hcd
        | ord oy' =>
          obtain ⟨w2, hbm, hw2_le⟩ := hcd
          obtain ⟨hy'B, hw2_pos, hbm2⟩ := isBlockMSTEdge_to_weight (outerRadialParams D cert hmst) hbm
          rw [hyB] at hy'B hbm2
          rcases le_total w1 w2 with h12 | h12
          · exact Or.inr (Or.inl ⟨ox, oy', w2, rfl, rfl, hy'B, hw2_pos, hw2_le, hbm2,
              Relation.ReflTransGen.tail (hlift (fun a ha => ha.trans h12) hpath1) ⟨w2, hbm, le_refl w2⟩⟩)
          · exact Or.inr (Or.inl ⟨ox, oy', w1, rfl, rfl, hy'B, hw1_pos, hw1_le, hbm1,
              Relation.ReflTransGen.tail hpath1 ⟨w2, hbm, h12⟩⟩)
      | inr p =>
        obtain ⟨hown, th, hth, hth_le⟩ := hcd
        obtain ⟨k, hk1, hk2⟩ := ctx.glob_covers_theta (.ord oy) hth
        by_cases hw1_lt : w1 < 2 * ctx.globGrid.base k
        · exact Or.inr (Or.inr ⟨k, hleP_down hk1 hth_le,
            Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1) ⟨hown, th, hth, hk2⟩,
            .ord oy, hlift (fun a ha => lt_of_le_of_lt ha hw1_lt) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hk2)⟩)
        · push Not at hw1_lt
          obtain ⟨e1, he1, hwe1⟩ := hbm1
          have hns0 := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) _ e1 he1
          have hAtt0 : ctx.blkHasAtt ((outerRadialParams D cert hmst).blockOf ox) :=
            (ctx.blkHasAtt_iff _).mpr ⟨oy, hyB, by rw [hth]; exact WithTop.coe_lt_top _⟩
          have hAl0 : ctx.blkAligned ((outerRadialParams D cert hmst).blockOf ox) := by
            by_contra hna
            obtain ⟨thU, aU, _, _, ha_le, _, hth_const, hedge_lt, _, _, _, _⟩ :=
              ctx.unaligned_spec ((outerRadialParams D cert hmst).blockOf ox) hns0 hna hAtt0
            have := WithTop.coe_injective (hth.symm.trans (hth_const oy hyB))
            have hlt := hedge_lt e1; rw [hwe1] at hlt; linarith
          have hcut_le : ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf ox) ≤ w1 := by
            have hno := outer_no_join_below_cutoff D cert hmst
              (ctx.blkCutoff_le_scale ((outerRadialParams D cert hmst).blockOf ox)) hyB hth
            linarith
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((outerRadialParams D cert hmst).blockOf ox) hAl0 e1 (hwe1.symm ▸ hcut_le)
          rw [hwe1] at hk2_1 hk2_2
          have hth_lt2 : th < 2 * ctx.globGrid.base k2 := lt_of_lt_of_le hk2 (hw1_lt.trans (le_of_lt hk2_2))
          exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hw1_le,
            Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1) ⟨hown, th, hth, hth_lt2⟩,
            .ord oy, hlift (fun a ha => lt_of_le_of_lt ha hk2_2) hpath1,
            Or.inl (by rw [hth]; exact WithTop.coe_lt_coe.mpr hth_lt2)⟩)
    · cases c with
      | inl zc =>
        cases d with
        | inl zd =>
          cases zc with
          | treeIn _ => cases zd <;> simp [OuterJoinEdge] at hcd
          | treeOut _ => cases zd <;> simp [OuterJoinEdge] at hcd
          | ord oy =>
            cases zd with
            | treeIn _ => simp [OuterJoinEdge] at hcd
            | treeOut _ => simp [OuterJoinEdge] at hcd
            | ord oy' =>
              obtain ⟨w2, hbm, hw2_le⟩ := hcd
              by_cases hw2_lt : w2 < 2 * ctx.globGrid.base k1
              · exact Or.inr (Or.inr ⟨k1, hk1_le, Relation.ReflTransGen.tail hpath1 ⟨w2, hbm, hw2_lt⟩, z1, hz1_path, hz1_act⟩)
              · push Not at hw2_lt
                obtain ⟨_, _, e2, he2, hwe2⟩ := isBlockMSTEdge_to_weight (outerRadialParams D cert hmst) hbm
                have hnsy := blockSize_ge_two_of_mem_blockMST (outerRadialParams D cert hmst) _ e2 he2
                have hsymm_k1 : ∀ {u v : OuterJoinVertex D cert hmst},
                    Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k1)) u v →
                    Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < 2 * ctx.globGrid.base k1)) v u := by
                  intro u v h; induction h with
                  | refl => exact .refl
                  | tail _ hst ihs => exact Relation.ReflTransGen.head (outerJoinEdge_symm D cert hmst hst) ihs
                have hy_z1 : OuterJoinConnected D cert hmst (· < 2 * ctx.globGrid.base k1) (.ord oy) z1 :=
                  Relation.ReflTransGen.trans (hsymm_k1 hpath1) hz1_path
                have ⟨hcut_le_k1, hna_spec⟩ :=
                  outer_active_overlap_block_bound D cert hmst ctx hnsy rfl hy_z1 hz1_act
                have hAl_y : ctx.blkAligned ((outerRadialParams D cert hmst).blockOf oy) := by
                  by_contra hna
                  obtain ⟨hAtt, hsep_lt⟩ := hna_spec hna
                  obtain ⟨_, aU, _, _, _, _, _, hedge_lt, hsep_eq, _, _, _⟩ :=
                    ctx.unaligned_spec ((outerRadialParams D cert hmst).blockOf oy) hnsy hna hAtt
                  have hlt := hwe2 ▸ hedge_lt e2
                  have hw_ls := hwe2 ▸ ctx.localSteps_cov ((outerRadialParams D cert hmst).blockOf oy) hnsy e2
                  have hsep_ls := hsep_lt ctx.localSteps
                  have hle_min : w2 < min ((2 : ℝ) ^ (ctx.localSteps + 1) * ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf oy)) (aU / 2) := by
                    refine lt_min ?_ hlt
                    have hcut_pos := ctx.blkCutoff_pos ((outerRadialParams D cert hmst).blockOf oy) hnsy
                    have : (2 : ℝ) ^ ctx.localSteps ≤ (2 : ℝ) ^ (ctx.localSteps + 1) :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
                    nlinarith
                  rw [← hsep_eq ctx.localSteps] at hle_min
                  linarith [ctx.globGrid.base_pos k1]
                have hcut_le_w2 : ctx.blkCutoff ((outerRadialParams D cert hmst).blockOf oy) ≤ w2 := by linarith [ctx.globGrid.base_pos k1]
                obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_aligned_edge ((outerRadialParams D cert hmst).blockOf oy) hAl_y e2 (hwe2.symm ▸ hcut_le_w2)
                rw [hwe2] at hk2_1 hk2_2
                have h12 : 2 * ctx.globGrid.base k1 ≤ 2 * ctx.globGrid.base k2 := by linarith
                exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hw2_le,
                  Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha h12) hpath1) ⟨w2, hbm, hk2_2⟩,
                  z1, hlift (fun a ha => lt_of_lt_of_le ha h12) hz1_path, hact_mono h12 hz1_act⟩)
        | inr p =>
          obtain ⟨hown, th, hth, hth_le⟩ := (outerJoinEdge_inl_inr D cert hmst leP zc p).mp hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta zc hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1)
                ((outerJoinEdge_inl_inr D cert hmst _ zc p).mpr ⟨hown, th, hth, hk2_2⟩),
              z1, hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩)
          · exact Or.inr (Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1
                ((outerJoinEdge_inl_inr D cert hmst _ zc p).mpr ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩),
              z1, hz1_path, hz1_act⟩)
      | inr p =>
        cases d with
        | inl zd =>
          obtain ⟨hown, th, hth, hth_le⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_theta zd hth
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hth_le,
              Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨hown, th, hth, hk2_2⟩,
              z1, hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩)
          · exact Or.inr (Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨hown, th, hth, lt_of_lt_of_le hk2_2 (by linarith)⟩,
              z1, hz1_path, hz1_act⟩)
        | inr q =>
          obtain ⟨e, he_cut, hwe_le, hor⟩ := hcd
          obtain ⟨k2, hk2_1, hk2_2⟩ := ctx.glob_covers_corridor e he_cut
          rcases le_total (ctx.globGrid.base k1) (ctx.globGrid.base k2) with h12 | h12
          · exact Or.inr (Or.inr ⟨k2, hleP_down hk2_1 hwe_le,
              Relation.ReflTransGen.tail (hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hpath1) ⟨e, he_cut, hk2_2, hor⟩,
              z1, hlift (fun a ha => lt_of_lt_of_le ha (by linarith)) hz1_path, hact_mono (by linarith) hz1_act⟩)
          · exact Or.inr (Or.inr ⟨k1, hk1_le,
              Relation.ReflTransGen.tail hpath1 ⟨e, he_cut, lt_of_lt_of_le hk2_2 (by linarith), hor⟩,
              z1, hz1_path, hz1_act⟩)

/-- Inside any part `p`, all states are `StateDirSCC` under `zeroedOuterLen < W` for every `W > 0`! -/
theorem sameOuterPart_implies_zeroed_scc {W : ℝ} (hW : 0 < W)
    {u v : Fin (outerStateGraph D cert hmst).N}
    (hsp : SameOuterPart D cert hmst ctx u v) :
    StateDirSCC (outerStateGraph D cert hmst) (fun i => zeroedOuterLen D cert hmst ctx i < W) u v := by
  let DS := outerStateGraph D cert hmst
  let eqv := outerStateEquiv D cert hmst
  rcases hsp with rfl | ⟨B, ox, oy, hns, hux, hvy, hxB, hyB, hconn⟩
  · exact stateDirSCC_refl DS _ u
  · have hcut_pos : 0 < ctx.blkCutoff B := ctx.blkCutoff_pos B hns
    -- Induct on `hconn` to get a walk of `< ctx.blkCutoff B` intrastate edges inside the SAME part!
    have hdir : ∀ {a c : Fin DS.N} {oa oc : StateVertex (outerRadialParams D cert hmst)},
        eqv.symm a = .ord oa → eqv.symm c = .ord oc →
        (outerRadialParams D cert hmst).blockOf oa = B →
        OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord oa) (.ord oc) →
        StateDirReach DS (fun i => zeroedOuterLen D cert hmst ctx i < W) a c := by
      intro a c oa oc ha hc haB hco
      have hgen : ∀ v : OuterJoinVertex D cert hmst,
          Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) (.inl (.ord oa)) v →
          ∃ ov : StateVertex (outerRadialParams D cert hmst),
            v = .inl (.ord ov) ∧ (outerRadialParams D cert hmst).blockOf ov = B ∧
            StateDirReach DS (fun i => zeroedOuterLen D cert hmst ctx i < W) a (eqv (.ord ov)) := by
        intro v hv
        induction hv with
        | refl =>
          have haeq : eqv (.ord oa) = a := by rw [← ha]; exact eqv.apply_symm_apply a
          exact ⟨oa, rfl, haB, by rw [haeq]; exact stateDirReach_refl DS _ a⟩
        | @tail x1 x2 hpre hstep ih =>
          obtain ⟨o1, rfl, ho1B, hr1⟩ := ih
          cases x2 with
          | inr p =>
            obtain ⟨_, th, hth, hlt⟩ := hstep
            exact absurd hlt (outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) ho1B hth)
          | inl z2 =>
            cases z2 with
            | treeIn _ => simp [OuterJoinEdge] at hstep
            | treeOut _ => simp [OuterJoinEdge] at hstep
            | ord o2 =>
              obtain ⟨w, hbm, hw_lt⟩ := hstep
              obtain ⟨j, harc_j, _⟩ := hasArc_of_isBlockMSTEdge (outerRadialParams D cert hmst) hbm
              have ho2B : (outerRadialParams D cert hmst).blockOf o2 = B :=
                (((outerRadialParams D cert hmst).blockOf_eq_iff o1 o2).mpr
                  (Relation.ReflTransGen.single ⟨j, harc_j⟩)).symm.trans ho1B
              have haug : AugHasArc D cert hmst (.ord o1) (.ord o2) (.ord (.intrastate j)) :=
                ⟨o1, o2, rfl, rfl, harc_j⟩
              have hmem_al : (AugState.ord o1, AugState.ord o2, AugArcKind.ord (.intrastate j)) ∈
                  outerArcList D cert hmst :=
                (mem_outerArcList_iff D cert hmst _ _ _).mpr haug
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_al
              let e_ds : Fin DS.M := ⟨idx, hidx_lt⟩
              have he_src : DS.src e_ds = eqv (.ord o1) := by
                change eqv ((outerArcList D cert hmst)[idx]'hidx_lt).1 = _; rw [hidx_eq]
              have he_dst : DS.dst e_ds = eqv (.ord o2) := by
                change eqv ((outerArcList D cert hmst)[idx]'hidx_lt).2.1 = _; rw [hidx_eq]
              have hsp12 : SameOuterPart D cert hmst ctx (DS.src e_ds) (DS.dst e_ds) := by
                rw [he_src, he_dst]
                exact Or.inr ⟨B, o1, o2, hns, by rw [Equiv.symm_apply_apply], by rw [Equiv.symm_apply_apply],
                  ho1B, ho2B, Relation.ReflTransGen.single ⟨w, hbm, hw_lt⟩⟩
              have hz_lt : zeroedOuterLen D cert hmst ctx e_ds < W := by
                unfold zeroedOuterLen; rw [if_pos hsp12]; exact hW
              exact ⟨o2, rfl, ho2B, stateDirReach_trans hr1 ⟨.cons e_ds he_src he_dst (.nil _), hz_lt, trivial⟩⟩
      obtain ⟨ov, hov, _, hr⟩ := hgen (.inl (.ord oc)) hco
      cases hov
      have hceq : eqv (.ord oc) = c := by rw [← hc]; exact eqv.apply_symm_apply c
      rwa [hceq] at hr
    have hsymm : OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord oy) (.ord ox) := by
      have hgen : ∀ a c : OuterJoinVertex D cert hmst,
          Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) a c →
          Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B)) c a := fun a c h => by
        induction h with
        | refl => exact .refl
        | tail _ hst ih => exact Relation.ReflTransGen.head (outerJoinEdge_symm D cert hmst hst) ih
      exact hgen _ _ hconn
    exact ⟨hdir hux hvy hxB hconn, hdir hvy hux hyB hsymm⟩

/-- Exact characterization of `StateDirSCC` under `zeroedOuterLen < W` (`W > 0`):
equivalent to `SameOuterPart ctx u v ∨ OuterJoinConnected (· < W) (eqv.symm u) (eqv.symm v)`! -/
theorem zeroed_scc_iff_part_or_join {W : ℝ} (hW : 0 < W)
    (u v : Fin (outerStateGraph D cert hmst).N) :
    StateDirSCC (outerStateGraph D cert hmst) (fun i => zeroedOuterLen D cert hmst ctx i < W) u v ↔
    SameOuterPart D cert hmst ctx u v ∨
      OuterJoinConnected D cert hmst (· < W)
        ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  by_cases hsp : SameOuterPart D cert hmst ctx u v
  · exact ⟨fun _ => Or.inl hsp, fun _ => sameOuterPart_implies_zeroed_scc D cert hmst ctx hW hsp⟩
  · rw [zeroed_outer_scc_iff_orig D cert hmst ctx hW hsp,
      outerStateGraph_scc_iff_join D cert hmst hW (fun h1 h2 => lt_of_le_of_lt h1 h2)]
    simp [hsp]

end OuterJoinClassify

end SSSP.Outer
