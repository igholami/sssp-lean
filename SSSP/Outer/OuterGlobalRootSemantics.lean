import SSSP.Outer.OuterGlobalJoinLifting
import SSSP.Local.ClassedJoinForestConnectivity
import SSSP.Primitives.FiniteRecordConnectivity

/-! Full root connectivity of the actual global reconstruction. Finite paths
have positive finite bounds, so the already proved strict record semantics
suffice; no arbitrary-threshold rounded correctness is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

 theorem outer_exists_positive_above (w : ℝ) : ∃W : ℝ,0<W ∧ w<W := by
  refine ⟨max 0 w+1,?_,?_⟩
  · have h:=le_max_left (0:ℝ) w;linarith
  · have h:=le_max_right (0:ℝ) w;linarith

 theorem outerJoinEdge_exists_threshold {a b : OuterJoinVertex D cert hmst}
    (h : OuterJoinEdge D cert hmst (fun _ => True) a b) :
    ∃W : ℝ,0<W ∧ OuterJoinEdge D cert hmst (fun w => w<W) a b := by
  cases a with
  | inl z =>
    cases b with
    | inl y =>
      cases z <;> cases y <;> try { simp only [OuterJoinEdge] at h }
      obtain ⟨w,hMST,_⟩ := h
      obtain ⟨W,hW,hw⟩ := outer_exists_positive_above w
      exact ⟨W,hW,⟨w,hMST,hw⟩⟩
    | inr pivot =>
      obtain ⟨howner,w,htheta,_⟩ := (outerJoinEdge_inl_inr D cert hmst _ _ _).mp h
      obtain ⟨W,hW,hw⟩ := outer_exists_positive_above w
      exact ⟨W,hW,(outerJoinEdge_inl_inr D cert hmst _ _ _).mpr ⟨howner,w,htheta,hw⟩⟩
  | inr pivot =>
    cases b with
    | inl z =>
      obtain ⟨howner,w,htheta,_⟩ := (outerJoinEdge_inl_inr D cert hmst _ _ _).mp (outerJoinEdge_symm D cert hmst h)
      obtain ⟨W,hW,hw⟩ := outer_exists_positive_above w
      exact ⟨W,hW,outerJoinEdge_symm D cert hmst
        ((outerJoinEdge_inl_inr D cert hmst _ _ _).mpr ⟨howner,w,htheta,hw⟩)⟩
    | inr other =>
      obtain ⟨e,he,_,hor⟩ := h
      obtain ⟨W,hW,hw⟩ := outer_exists_positive_above (G.w e)
      exact ⟨W,hW,⟨e,he,hw,hor⟩⟩

 theorem outerJoinPath_exists_threshold {a b : OuterJoinVertex D cert hmst}
    (path : Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun _ => True)) a b) :
    ∃W : ℝ,0<W ∧ Relation.ReflTransGen (OuterJoinEdge D cert hmst (fun w => w<W)) a b := by
  induction path with
  | refl => exact ⟨1,by norm_num,Relation.ReflTransGen.refl⟩
  | @tail mid finish hab hbc ih =>
    obtain ⟨x,hx,hpath⟩ := ih
    obtain ⟨y,hy,hedge⟩ := outerJoinEdge_exists_threshold hbc
    refine ⟨max x y,hx.trans_le (le_max_left _ _),Relation.ReflTransGen.tail (b:=mid) ?_ ?_⟩
    · exact outerJoinConnected_mono D cert hmst (fun w hw => hw.trans_le (le_max_left x y)) hpath
    · exact outerJoinEdge_mono D cert hmst (fun w hw => hw.trans_le (le_max_right x y)) hedge

 theorem outerGlobalCoarse_join_true (ctx : OuterGridCtx D cert hmst)
    {u v : Fin (outerStateGraph D cert hmst).N} (same : outerGlobalCoarse ctx u v) :
    OuterJoinConnected D cert hmst (fun _ => True)
      ((outerStateEquiv D cert hmst).symm u) ((outerStateEquiv D cert hmst).symm v) := by
  rcases same with same|⟨B,ox,oy,hns,hal,hu,hv,hxB,hyB⟩
  · rcases same with rfl|⟨B,ox,oy,hns,hu,hv,hxB,hyB,path⟩
    · exact Relation.ReflTransGen.refl
    · rw [hu,hv]
      exact outerJoinConnected_mono D cert hmst (fun _ _ => True.intro) path
  · let x := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨ox,hxB⟩
    let y := (blockStateEquiv (outerRadialParams D cert hmst) B).symm ⟨oy,hyB⟩
    have hx : (blockStateEquiv (outerRadialParams D cert hmst) B x).val=ox :=
      congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨ox,hxB⟩)
    have hy : (blockStateEquiv (outerRadialParams D cert hmst) B y).val=oy :=
      congrArg Subtype.val ((blockStateEquiv (outerRadialParams D cert hmst) B).apply_symm_apply ⟨oy,hyB⟩)
    obtain ⟨walk,honly⟩ := (blockMST (outerRadialParams D cert hmst) B).connected x y
    have hpath := outer_blockMST_walk_joinConnected D cert hmst (leW:=fun _ => True)
      (fun _ _ => True.intro) B walk honly True.intro
    rw [hu,hv]
    simpa only [hx,hy] using hpath

variable {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)
  (threshold : Fin n → WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGlobalAllRecords_connected_iff (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (x y : AugState D cert hmst) :
    ufEquiv (((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original).map
      (fun r => UFOp.union r.1 r.2.1))
      (outerGlobalJoinIndex terminals (.inl x)) (outerGlobalJoinIndex terminals (.inl y)) ↔
      OuterJoinConnected D cert hmst (fun _ => True) x y := by
  rw [recordUnion_exists_strict_threshold]
  constructor
  · rintro ⟨W,hW,hpath⟩
    rcases (outerGlobalRecords_connected_iff terminals threshold hthreshold cuts hcuts hcomplete W hW x y).mp hpath with hid|hjoin
    · have hcoarse := outerGlobalTerminals_same_coarse terminals hid
      simpa only [Equiv.symm_apply_apply] using outerGlobalCoarse_join_true (mkOuterGridCtxOf D cert hmst p.inputs) hcoarse
    · exact outerJoinConnected_mono D cert hmst (fun _ _ => True.intro) hjoin
  · intro hjoin
    obtain ⟨W,hW,hpath⟩ := outerJoinPath_exists_threshold hjoin
    exact ⟨W,hW,outerJoinPath_global_records terminals threshold hthreshold cuts hcuts hcomplete W hpath⟩

theorem outerGlobalClassForest_global_join (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (x y : AugState D cert hmst) :
    (buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.forest.sameComponent
      ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.leaf
        (outerGlobalJoinIndex terminals (.inl x)))
      ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.leaf
        (outerGlobalJoinIndex terminals (.inl y))) ↔
      OuterJoinConnected D cert hmst (fun _ => True) x y := by
  apply (buildClassedJoinForest_connected _ _ _).trans
  simpa only [List.map_map,Function.comp_def] using
    outerGlobalAllRecords_connected_iff terminals threshold hthreshold cuts hcuts hcomplete x y

theorem outerGlobalClassForest_global_scc (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (u v : Fin (outerStateGraph D cert hmst).N) :
    (buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.forest.sameComponent
      ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.leaf
        (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm u))))
      ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.leaf
        (outerGlobalJoinIndex terminals (.inl ((outerStateEquiv D cert hmst).symm v)))) ↔
      StateDirSCC (outerStateGraph D cert hmst) (fun _ => True) u v := by
  exact (outerGlobalClassForest_global_join terminals threshold hthreshold cuts hcuts hcomplete _ _).trans
    (outerStateGraph_scc_iff_join D cert hmst True.intro (fun _ _ => True.intro) u v).symm

end SSSP.Outer
