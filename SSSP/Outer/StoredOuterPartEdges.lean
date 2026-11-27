import SSSP.Outer.OuterPartMSTConnectivity
import SSSP.Primitives.MSTSelection
import SSSP.Primitives.DependentTableValues
import SSSP.Primitives.DenseComponentPartition
import SSSP.Model.OperationCounts

/-! Compute subthreshold part edges from the edge IDs actually returned by the
block MST algorithm. No connectivity query or equivalence test is used by the
scan. It reads a weight and cutoff and performs the strict real comparison. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) (ctx : OuterGridCtx D cert hmst)

noncomputable def readOuterPartSelectedEdges {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :
    List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) →
      Comp (List (Fin n × Fin n))
  | [] => Comp.pure []
  | e :: rest =>
      let P := outerRadialParams D cert hmst
      let H := blockMultigraph P B
      Comp.bind (Comp.emit .arrayRead (H.w e)) fun w =>
      Comp.bind (Comp.emit .arrayRead (ctx.blkCutoff B)) fun cutoff =>
      Comp.bind (Comp.realLt w cutoff) fun below =>
      Comp.bind (Comp.emit .branch below) fun take =>
      Comp.bind (readOuterPartSelectedEdges index B rest) fun tail =>
        if take then
          Comp.bind (Comp.emit .arrayRead (H.u e)) fun u =>
          Comp.bind (Comp.emit .arrayRead (H.v e)) fun v =>
          Comp.bind (Comp.emit .arrayRead (index (.ord (blockStateEquiv P B u).val))) fun source =>
          Comp.bind (Comp.emit .arrayRead (index (.ord (blockStateEquiv P B v).val))) fun target =>
            Comp.emitN .arrayWrite 3 ((source,target) :: tail)
        else Comp.pure tail

@[simp] theorem readOuterPartSelectedEdges_val {n : ℕ}
    (index : AugState D cert hmst ≃ Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (readOuterPartSelectedEdges D cert hmst ctx index B edges).val = edges.filterMap (fun e =>
      if (blockMultigraph (outerRadialParams D cert hmst) B).w e < ctx.blkCutoff B then
        some (index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val),
          index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val))
      else none) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [readOuterPartSelectedEdges,Comp.bind_val',Comp.emit_val,Comp.realLt,ih,
        List.filterMap_cons]
      by_cases hw : (blockMultigraph (outerRadialParams D cert hmst) B).w e < ctx.blkCutoff B <;>
        simp only [hw,decide_true,decide_false,Bool.false_eq_true,
          ↓reduceIte,Comp.bind_val',Comp.emit_val,Comp.emitN_val,Comp.pure_val]

theorem readOuterPartSelectedEdges_cost {n : ℕ}
    (index : AugState D cert hmst ≃ Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) :
    (readOuterPartSelectedEdges D cert hmst ctx index B edges).cost ≤ 11*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [readOuterPartSelectedEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLt]
      by_cases h : (blockMultigraph (outerRadialParams D cert hmst) B).w e < ctx.blkCutoff B <;>
        simp only [h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Comp.bind_cost',
          Comp.emit_cost,Comp.emitN_cost,Comp.pure_cost,List.length_cons] <;> omega

abbrev OuterBlockSelections := (B : Fin (outerRadialParams D cert hmst).numBlocks) →
  MSTSelection (blockMultigraph (outerRadialParams D cert hmst) B)
    (blockMultigraph_connected _ B) (blockSize_pos _ B)

noncomputable def buildOuterBlockSelections : Comp (OuterBlockSelections D cert hmst) :=
  buildDependentTable fun B => buildMSTSelection (blockMultigraph (outerRadialParams D cert hmst) B)
    (blockMultigraph_connected _ B) (blockSize_pos _ B)

noncomputable def appendPartEdgeRecords {n : ℕ} :
    List (Fin n × Fin n) → List (Fin n × Fin n) → Comp (List (Fin n × Fin n))
  | [],tail => Comp.pure tail
  | e :: rest,tail => Comp.bind (Comp.emit .arrayRead e) fun entry =>
      Comp.bind (appendPartEdgeRecords rest tail) fun suffix => Comp.emit .arrayWrite (entry :: suffix)

@[simp] theorem appendPartEdgeRecords_val {n : ℕ} (front tail : List (Fin n × Fin n)) :
    (appendPartEdgeRecords front tail).val = front ++ tail := by
  induction front with
  | nil => rfl
  | cons e rest ih => simp only [appendPartEdgeRecords,Comp.bind_val',Comp.emit_val,ih,List.cons_append]

@[simp] theorem appendPartEdgeRecords_cost {n : ℕ} (front tail : List (Fin n × Fin n)) :
    (appendPartEdgeRecords front tail).cost = 2*front.length := by
  induction front with
  | nil => rfl
  | cons e rest ih =>
      simp only [appendPartEdgeRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
      omega

noncomputable def readOuterPartBlockList {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (trees : OuterBlockSelections D cert hmst) :
    List (Fin (outerRadialParams D cert hmst).numBlocks) → Comp (List (Fin n × Fin n))
  | [] => Comp.pure []
  | B :: rest =>
      Comp.bind (Comp.emit .wordCmp (decide (2 ≤ blockSize (outerRadialParams D cert hmst) B))) fun nonsingleton =>
      Comp.bind (Comp.emit .branch nonsingleton) fun take =>
      Comp.bind (if take then readOuterPartSelectedEdges D cert hmst ctx index B (trees B).selected
        else Comp.pure []) fun current =>
      Comp.bind (readOuterPartBlockList index trees rest) fun tail =>
        appendPartEdgeRecords current tail

noncomputable def buildStoredOuterPartEdges {n : ℕ} (index : AugState D cert hmst ≃ Fin n) :
    Comp (List (Fin n × Fin n)) :=
  Comp.bind (buildOuterBlockSelections D cert hmst) fun trees =>
    readOuterPartBlockList D cert hmst ctx index trees (List.finRange _)

@[simp] theorem readOuterPartBlockList_val {n : ℕ}
    (index : AugState D cert hmst ≃ Fin n) (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (readOuterPartBlockList D cert hmst ctx index trees blocks).val = blocks.flatMap (fun B =>
      if 2 ≤ blockSize (outerRadialParams D cert hmst) B then
        (readOuterPartSelectedEdges D cert hmst ctx index B (trees B).selected).val else []) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
      simp only [readOuterPartBlockList,Comp.bind_val',Comp.emit_val,appendPartEdgeRecords_val,
        List.flatMap_cons,ih]
      by_cases h : 2 ≤ blockSize (outerRadialParams D cert hmst) B <;>
        simp only [h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_val]

 theorem readOuterPartSelectedEdges_mem {n : ℕ}
    (index : AugState D cert hmst ≃ Fin n)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (edges : List (Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)) (u v : Fin n) :
    (u,v) ∈ (readOuterPartSelectedEdges D cert hmst ctx index B edges).val ↔
      ∃e ∈ edges,(blockMultigraph (outerRadialParams D cert hmst) B).w e < ctx.blkCutoff B ∧
        u = index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val) ∧
        v = index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val) := by
  rw [readOuterPartSelectedEdges_val,List.mem_filterMap]
  constructor
  · rintro ⟨e,he,hpair⟩
    split_ifs at hpair with hw
    · exact ⟨e,he,hw,(Prod.mk.inj (Option.some.inj hpair)).1.symm,
        (Prod.mk.inj (Option.some.inj hpair)).2.symm⟩
  · rintro ⟨e,he,hw,rfl,rfl⟩
    exact ⟨e,he,by simp only [hw,↓reduceIte]⟩

 theorem buildStoredOuterPartEdges_mem {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (u v : Fin n) :
    (u,v) ∈ (buildStoredOuterPartEdges D cert hmst ctx index).val ↔
      ∃ (B : Fin (outerRadialParams D cert hmst).numBlocks)
        (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m),
        2 ≤ blockSize (outerRadialParams D cert hmst) B ∧
        e ∈ (blockMST (outerRadialParams D cert hmst) B).edges ∧
        (blockMultigraph (outerRadialParams D cert hmst) B).w e < ctx.blkCutoff B ∧
        u = index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).u e)).val) ∧
        v = index (.ord (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val) := by
  let trees := (buildOuterBlockSelections D cert hmst).val
  have hselected : ∀B e,e ∈ (trees B).selected ↔ e ∈ (blockMST (outerRadialParams D cert hmst) B).edges := by
    intro B e
    rw [←List.mem_toFinset,(trees B).selected_spec,(trees B).tree_eq]
    rfl
  change (u,v) ∈ (readOuterPartBlockList D cert hmst ctx index trees (List.finRange _)).val ↔ _
  rw [readOuterPartBlockList_val,List.mem_flatMap]
  simp only [List.mem_finRange,true_and]
  constructor
  · rintro ⟨B,hpair⟩
    split_ifs at hpair with hns
    · obtain ⟨e,he,hw,hs,ht⟩ := (readOuterPartSelectedEdges_mem D cert hmst ctx index B _ u v).mp hpair
      exact ⟨B,e,hns,(hselected B e).mp he,hw,hs,ht⟩
    · cases hpair
  · rintro ⟨B,e,hns,he,hw,hs,ht⟩
    refine ⟨B,?_⟩
    rw [if_pos hns]
    exact (readOuterPartSelectedEdges_mem D cert hmst ctx index B _ u v).mpr
      ⟨e,(hselected B e).mpr he,hw,hs,ht⟩

 theorem storedOuterPartEdge_step {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    {u v : Fin n} (he : (u,v) ∈ (buildStoredOuterPartEdges D cert hmst ctx index).val) :
    OuterPartMSTStep D cert hmst ctx
      (outerStateEquiv D cert hmst (index.symm u))
      (outerStateEquiv D cert hmst (index.symm v)) := by
  obtain ⟨B,e,hns,hselected,hw,rfl,rfl⟩ := (buildStoredOuterPartEdges_mem D cert hmst ctx index u v).mp he
  refine ⟨B,(blockStateEquiv _ B ((blockMultigraph _ B).u e)).val,
    (blockStateEquiv _ B ((blockMultigraph _ B).v e)).val,_,hns,?_,?_,?_,?_,hw⟩
  · simp only [Equiv.symm_apply_apply]
  · simp only [Equiv.symm_apply_apply]
  · exact (blockStateEquiv _ B ((blockMultigraph _ B).u e)).property
  · exact ⟨B,e,hselected,rfl,Or.inl ⟨rfl,rfl⟩⟩

 theorem storedOuterPartStep_edges {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    {u v : Fin n} (h : OuterPartMSTStep D cert hmst ctx
      (outerStateEquiv D cert hmst (index.symm u))
      (outerStateEquiv D cert hmst (index.symm v))) :
    (u,v) ∈ (buildStoredOuterPartEdges D cert hmst ctx index).val ∨
      (v,u) ∈ (buildStoredOuterPartEdges D cert hmst ctx index).val := by
  obtain ⟨B,x,y,w,hns,hx,hy,hxB,hedge,hw⟩ := h
  simp only [Equiv.symm_apply_apply] at hx hy
  have hu : u = index (.ord x) := by rw [←hx,Equiv.apply_symm_apply]
  have hv : v = index (.ord y) := by rw [←hy,Equiv.apply_symm_apply]
  obtain ⟨B',e,he,heweight,hends⟩ := hedge
  rcases hends with ⟨hxe,hye⟩ | ⟨hye,hxe⟩
  · have hB : B' = B := by
      have hb := (blockStateEquiv (outerRadialParams D cert hmst) B'
        ((blockMultigraph _ B').u e)).property
      rw [hxe] at hb
      exact hb.symm.trans hxB
    subst B'
    left
    apply (buildStoredOuterPartEdges_mem D cert hmst ctx index u v).mpr
    exact ⟨B,e,hns,he,heweight ▸ hw,by rw [hxe];exact hu,by rw [hye];exact hv⟩
  · have hB : B' = B := by
      have hb := (blockStateEquiv (outerRadialParams D cert hmst) B'
        ((blockMultigraph _ B').v e)).property
      rw [hxe] at hb
      exact hb.symm.trans hxB
    subst B'
    right
    apply (buildStoredOuterPartEdges_mem D cert hmst ctx index v u).mpr
    exact ⟨B,e,hns,he,heweight ▸ hw,by rw [hye];exact hv,by rw [hxe];exact hu⟩

 theorem storedOuterPartUnion_iff {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (u v : Fin n) :
    ufEquiv ((buildStoredOuterPartEdges D cert hmst ctx index).val.map
      (fun p => UFOp.union p.1 p.2)) u v ↔
      SameOuterPart D cert hmst ctx (outerStateEquiv D cert hmst (index.symm u))
        (outerStateEquiv D cert hmst (index.symm v)) := by
  constructor
  · intro h
    induction h with
    | rel a c hab =>
        obtain ⟨⟨x,y⟩,hm,he⟩ := List.mem_map.mp hab
        simp only [UFOp.union.injEq] at he
        have hp : (a,c) ∈ (buildStoredOuterPartEdges D cert hmst ctx index).val := by
          rcases he with ⟨rfl,rfl⟩
          exact hm
        exact outerPartMSTStep_same D cert hmst ctx (storedOuterPartEdge_step D cert hmst ctx index hp)
    | refl a => exact sameOuterPart_refl D cert hmst ctx _
    | symm a c hab ih => exact sameOuterPart_symm D cert hmst ctx ih
    | trans a c d hac hcd ih1 ih2 => exact sameOuterPart_trans D cert hmst ctx ih1 ih2
  · intro h
    have hclosure := (sameOuterPart_iff_mstClosure D cert hmst ctx _ _).mp h
    let canonical := outerStateEquiv D cert hmst
    have lift : ∀{a c},Relation.ReflTransGen (OuterPartMSTStep D cert hmst ctx) a c →
        ufEquiv ((buildStoredOuterPartEdges D cert hmst ctx index).val.map
          (fun p => UFOp.union p.1 p.2)) (index (canonical.symm a)) (index (canonical.symm c)) := by
      intro a c hc
      induction hc with
      | refl => exact Relation.EqvGen.refl _
      | @tail c d hprev hstep ih =>
          have hstep' : OuterPartMSTStep D cert hmst ctx
              (canonical (index.symm (index (canonical.symm c))))
              (canonical (index.symm (index (canonical.symm d)))) := by
            simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hstep
          rcases storedOuterPartStep_edges D cert hmst ctx index hstep' with hf | hb
          · exact Relation.EqvGen.trans _ _ _ ih
              (Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨_,hf,rfl⟩))
          · exact Relation.EqvGen.trans _ _ _ ih
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨_,hb,rfl⟩)))
    simpa only [canonical,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using lift hclosure

 theorem readOuterPartBlockList_cost {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
    (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (readOuterPartBlockList D cert hmst ctx index trees blocks).cost ≤
      2*blocks.length+13*(blocks.map (fun B => (trees B).selected.length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
      have hread := readOuterPartSelectedEdges_cost D cert hmst ctx index B (trees B).selected
      have hlen : (readOuterPartSelectedEdges D cert hmst ctx index B (trees B).selected).val.length ≤
          (trees B).selected.length := by
        rw [readOuterPartSelectedEdges_val]
        exact List.length_filterMap_le _ _
      simp only [readOuterPartBlockList,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      by_cases hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B <;>
        simp only [hns,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,
          Comp.pure_val,appendPartEdgeRecords_cost,List.length_nil,List.length_cons,
          List.map_cons,List.sum_cons]
      all_goals omega

 theorem buildStoredOuterPartEdges_length_le {n : ℕ} (index : AugState D cert hmst ≃ Fin n) :
    (buildStoredOuterPartEdges D cert hmst ctx index).val.length ≤
      ∑B : Fin (outerRadialParams D cert hmst).numBlocks,
        (blockMultigraph (outerRadialParams D cert hmst) B).m := by
  let trees := (buildOuterBlockSelections D cert hmst).val
  have hlen : ∀blocks : List (Fin (outerRadialParams D cert hmst).numBlocks),
      (readOuterPartBlockList D cert hmst ctx index trees blocks).val.length ≤
        (blocks.map (fun B => (blockMultigraph (outerRadialParams D cert hmst) B).m)).sum := by
    intro blocks
    induction blocks with
    | nil => rfl
    | cons B rest ih =>
        have hs : (trees B).selected.length ≤ (blockMultigraph (outerRadialParams D cert hmst) B).m := by
          simpa only [Fintype.card_fin] using (trees B).selected_nodup.length_le_card
        have hr : (readOuterPartSelectedEdges D cert hmst ctx index B (trees B).selected).val.length ≤
            (trees B).selected.length := by
          rw [readOuterPartSelectedEdges_val]
          exact List.length_filterMap_le _ _
        simp only [readOuterPartBlockList,Comp.bind_val',Comp.emit_val,appendPartEdgeRecords_val,
          List.length_append,List.map_cons,List.sum_cons]
        by_cases hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B <;>
          simp only [hns,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_val,List.length_nil]
        all_goals omega
  have h := hlen (List.finRange _)
  change (readOuterPartBlockList D cert hmst ctx index trees (List.finRange _)).val.length ≤ _
  simpa only [←List.ofFn_eq_map,List.sum_ofFn] using h

end SSSP.Outer
