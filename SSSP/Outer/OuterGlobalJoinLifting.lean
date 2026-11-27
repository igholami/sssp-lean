import SSSP.Outer.OuterGlobalJoinProjection
import SSSP.Outer.OuterGlobalActiveFibers

/-! Lift actual global event paths across active contracted fibers. Distinct
computed terminal IDs are connected exactly when their original states are
connected in the threshold join graph; equal IDs are expanded by the inner forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST growthPass
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)
  (threshold : Fin n → WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

 theorem outerGlobalRecord_active_edge (r : WeightedMergeRecord (terminals.partition.size+G.n))
    (hr : r∈(buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original)
    (W : ℝ) (hw : r.2.2<W) :
    ∃a b : OuterJoinVertex D cert hmst,
      outerGlobalJoinIndex terminals a=r.1 ∧ outerGlobalJoinIndex terminals b=r.2.1 ∧
      outerGlobalJoinActive (p:=p) W a ∧ outerGlobalJoinActive (p:=p) W b ∧
        OuterJoinEdge D cert hmst (fun w => w<W) a b := by
  rcases (buildOuterGlobalEvents_original_mem terminals threshold hthreshold cuts hcuts r).mp hr with
    ⟨z,w,hz,rfl⟩|⟨e,he,rfl⟩|⟨B,e,hal,he,habove,rfl⟩
  · refine ⟨.inl z,.inr ⟨D.owner (augPhys D cert hmst z),D.owner_mem_A _⟩,rfl,rfl,?_,True.intro,?_⟩
    · exact Or.inl (by rw [hz];exact WithTop.coe_lt_coe.mpr hw)
    · exact (outerJoinEdge_inl_inr D cert hmst _ _ _).mpr ⟨rfl,w,hz,hw⟩
  · refine ⟨.inr ⟨D.owner (G.u e),D.owner_mem_A _⟩,.inr ⟨D.owner (G.v e),D.owner_mem_A _⟩,
      rfl,rfl,True.intro,True.intro,?_⟩
    exact ⟨e,hcuts e he,hw,Or.inl ⟨rfl,rfl⟩⟩
  · let ox := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).u e)).val
    let oy := (blockStateEquiv (outerRadialParams D cert hmst) B ((blockMultigraph _ B).v e)).val
    have hxB : (outerRadialParams D cert hmst).blockOf ox=B :=
      (blockStateEquiv _ B ((blockMultigraph _ B).u e)).property
    have hyB : (outerRadialParams D cert hmst).blockOf oy=B :=
      (blockStateEquiv _ B ((blockMultigraph _ B).v e)).property
    have hcut : p.inputs.cutoff B<W := habove.trans_lt hw
    have hcanonical : e∈(blockMST (outerRadialParams D cert hmst) B).edges := by
      rw [←List.mem_toFinset,(terminals.trees B).selected_spec,(terminals.trees B).tree_eq] at he
      exact he
    refine ⟨.inl (.ord ox),.inl (.ord oy),rfl,rfl,?_,?_,?_⟩
    · refine Or.inr ⟨ox,rfl,?_,?_⟩
      · change p.inputs.aligned ((outerRadialParams D cert hmst).blockOf ox)=true
        simpa only [hxB] using hal
      · change p.inputs.cutoff ((outerRadialParams D cert hmst).blockOf ox)<W
        simpa only [hxB] using hcut
    · refine Or.inr ⟨oy,rfl,?_,?_⟩
      · change p.inputs.aligned ((outerRadialParams D cert hmst).blockOf oy)=true
        simpa only [hyB] using hal
      · change p.inputs.cutoff ((outerRadialParams D cert hmst).blockOf oy)<W
        simpa only [hyB] using hcut
    · exact ⟨_,⟨B,e,hcanonical,rfl,Or.inl ⟨rfl,rfl⟩⟩,hw⟩

 theorem outerGlobalRecords_active_lift (W : ℝ) (hW : 0<W)
    (x y : AugState D cert hmst)
    (different : terminals.stateTerminal (index x)≠terminals.stateTerminal (index y))
    (path : Relation.EqvGen (strictWeightedRecordEdge
      ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (outerGlobalJoinIndex terminals (.inl x)) (outerGlobalJoinIndex terminals (.inl y))) :
    IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) W x ∧
      IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs) W y ∧
        OuterJoinConnected D cert hmst (fun w => w<W) x y := by
  apply active_projection_lift (outerGlobalJoinIndex terminals) (outerGlobalJoinActive (p:=p) W)
    (OuterJoinEdge D cert hmst (fun w => w<W)) _
    (fun a b h => outerJoinEdge_symm D cert hmst h)
    (outerGlobalJoinIndex_active_fiber terminals W hW) ?_ ?_ path
  · intro a b hab
    obtain ⟨w,hr,hw⟩ := hab
    exact outerGlobalRecord_active_edge terminals threshold hthreshold cuts hcuts (a,b,w) hr W hw
  · intro he
    have hv := congrArg (fun v : Fin (terminals.partition.size+G.n) => v.val) he
    apply different
    apply Fin.ext
    exact hv

 theorem outerGlobalRecords_connected_iff (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (W : ℝ) (hW : 0<W) (x y : AugState D cert hmst) :
    Relation.EqvGen (strictWeightedRecordEdge
      ((buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map ClassifiedJoinRecord.original) W)
      (outerGlobalJoinIndex terminals (.inl x)) (outerGlobalJoinIndex terminals (.inl y)) ↔
    terminals.stateTerminal (index x)=terminals.stateTerminal (index y) ∨
      OuterJoinConnected D cert hmst (fun w => w<W) x y := by
  constructor
  · intro h
    by_cases he : terminals.stateTerminal (index x)=terminals.stateTerminal (index y)
    · exact Or.inl he
    · exact Or.inr (outerGlobalRecords_active_lift terminals threshold hthreshold cuts hcuts W hW x y he h).2.2
  · rintro (he|hjoin)
    · have hid : outerGlobalJoinIndex terminals (.inl x)=outerGlobalJoinIndex terminals (.inl y) :=
        congrArg (Fin.castAdd G.n) he
      rw [hid]
      exact Relation.EqvGen.refl _
    · exact outerJoinPath_global_records terminals threshold hthreshold cuts hcuts hcomplete W hjoin

 theorem outerGlobalClassForest_connected_strict (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (i : Fin p.support.grid.len) (x y : AugState D cert hmst) :
    ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query
      (outerGlobalJoinIndex terminals (.inl x)) (outerGlobalJoinIndex terminals (.inl y))).val<
        (p.support.grid.base i : WithTop ℝ) ↔
    terminals.stateTerminal (index x)=terminals.stateTerminal (index y) ∨
      OuterJoinConnected D cert hmst (fun w => w<p.support.grid.base i) x y := by
  exact (buildClassedJoinForest_strict_boundary _ i _ _).trans
    (outerGlobalRecords_connected_iff terminals threshold hthreshold cuts hcuts hcomplete _ (p.support.grid.base_pos i) x y)

 theorem outerGlobalClassForest_connected_boundary (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (i : Fin p.support.grid.len) (x y : AugState D cert hmst) :
    ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.index.query
      (outerGlobalJoinIndex terminals (.inl x)) (outerGlobalJoinIndex terminals (.inl y))).val≤
        (p.support.grid.base i : WithTop ℝ) ↔
    terminals.stateTerminal (index x)=terminals.stateTerminal (index y) ∨
      OuterJoinConnected D cert hmst (fun w => w<2*p.support.grid.base i) x y := by
  exact ((buildClassedJoinForest (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val).val.threshold i _ _).trans
    (outerGlobalRecords_connected_iff terminals threshold hthreshold cuts hcuts hcomplete _
      (by linarith [p.support.grid.base_pos i]) x y)

end SSSP.Outer
