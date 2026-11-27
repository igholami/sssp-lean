import SSSP.Outer.OuterInnerOriginalCompleteness
import SSSP.Primitives.FiniteDownwardThreshold

/-! A bounded downward original-weight predicate has exact inner raw SCC
semantics below the first attachment. Finite threshold witnesses are erased. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

 def outerInnerPredicateEdge (out : OuterInnerForest p index parts terminals.trees) (P : ℝ→Prop)
    (u v : Fin parts.size) : Prop := ∃w,(u,v,w)∈outerInnerOriginalRecords terminals out ∧ P w

theorem outerInnerOriginal_predicate_scc
    (out : OuterInnerForest p index parts terminals.trees)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) (hal : p.inputs.aligned B=false)
    (hns : 2≤blockSize (outerRadialParams D cert hmst) B)
    (ox : StateVertex (outerRadialParams D cert hmst))
    (hxB : (outerRadialParams D cert hmst).blockOf ox=B)
    (P : ℝ→Prop) (hzero : P 0) (hdown : ∀{a c},a≤c → P c → P a)
    (hcut : P (p.inputs.cutoff B)) (cap : ℝ) (hcap : 0<cap)
    (hbound : ∀w,P w → w<cap)
    (noJoin : ∀z : StateVertex (outerRadialParams D cert hmst),
      (outerRadialParams D cert hmst).blockOf z=B →
      ∀th : ℝ,augTheta D cert hmst (.ord z)=(th : WithTop ℝ) → ¬th<cap)
    (y : AugState D cert hmst) (s t : Fin (outerStateGraph D cert hmst).N)
    (hs : (outerStateEquiv D cert hmst).symm s=.ord ox)
    (ht : (outerStateEquiv D cert hmst).symm t=y) :
    Relation.EqvGen (outerInnerPredicateEdge terminals out P)
      (parts.part (index (.ord ox))) (parts.part (index y)) ↔
    StateDirSCC (outerStateGraph D cert hmst) (fun e => P ((outerStateGraph D cert hmst).len e))
      s t := by
  let records := outerInnerOriginalRecords terminals out
  let weights := p.inputs.cutoff B :: (records.map (fun r => r.2.2) ++ List.ofFn (outerStateGraph D cert hmst).len)
  obtain ⟨V,hV,hVcap,hgap⟩ := finite_downward_threshold weights P hzero hdown cap hcap (fun x _ hx => hbound x hx)
  have hcutV : p.inputs.cutoff B≤V := ((hgap _ List.mem_cons_self).mpr hcut).le
  have hrec : ∀r∈records,r.2.2<V ↔ P r.2.2 := by
    intro r hr
    apply hgap
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  have hrel : strictWeightedRecordEdge records V=outerInnerPredicateEdge terminals out P := by
    funext a b
    apply propext
    constructor
    · rintro ⟨w,hr,hw⟩
      exact ⟨w,hr,(hrec (a,b,w) hr).mp hw⟩
    · rintro ⟨w,hr,hw⟩
      exact ⟨w,hr,(hrec (a,b,w) hr).mpr hw⟩
  have hpred : (fun e => (outerStateGraph D cert hmst).len e<V)=
      (fun e => P ((outerStateGraph D cert hmst).len e)) := by
    funext e
    apply propext
    apply hgap
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨e,rfl⟩
  have hjoin : Relation.EqvGen (strictWeightedRecordEdge records V)
      (parts.part (index (.ord ox))) (parts.part (index y)) ↔
      OuterJoinConnected D cert hmst (fun w => w<V) (.ord ox) y := by
    constructor
    · exact outerInnerOriginal_connected_sound terminals out B ox hxB V hcutV y
    · apply outerInnerOriginal_connected_complete terminals out B hal hns ox hxB V ?_ y
      intro z hz th hth hlt
      exact noJoin z hz th hth (hlt.trans hVcap)
  have hscc := outerStateGraph_scc_iff_join D cert hmst (leW:=fun w => w<V) hV
    (by intro a c hac hc;exact hac.trans_lt hc)
    s t
  rw [hs,ht] at hscc
  rw [hpred] at hscc
  rw [←hrel]
  exact hjoin.trans hscc.symm

end SSSP.Outer
