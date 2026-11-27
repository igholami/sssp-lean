import SSSP.Outer.OuterGraftedInnerSCC
import SSSP.Outer.OuterGraftedActiveGlobalSCC
import SSSP.Outer.OuterGraftedGlobalActivity
import SSSP.Outer.OuterGraftedQueryOrigin
import SSSP.Outer.OuterGlobalOrdinaryFibers
import SSSP.Outer.OuterGraftedGlobalSCC
import SSSP.Local.ForestWeightedPairBottleneckCertificates

/-! Original graph semantics of every positive actual final bottleneck. The
proof splits the actual terminal pair, rather than assuming node categories. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalClassForest buildOuterInnerForest buildOuterPrunedInnerForest outerSeparateSteps
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_weighted_pair_semantics (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀out : OuterGraftedForest global,
      WeightedPairBottleneckSemantics (outerStateGraph D cert hmst) out.expansion.result.forest out.expansion.result.height
        (fun s => out.expansion.result.terminalLeaf (parts.part (index ((outerStateEquiv D cert hmst).symm s)))) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀out : OuterGraftedForest global,_
  intro out
  let state := (outerStateEquiv D cert hmst).symm
  let toPart : Fin (outerStateGraph D cert hmst).N→Fin parts.size := fun s => parts.part (index (state s))
  let q := forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
  have boundary : ∀(a b : Fin (outerStateGraph D cert hmst).N) (H : ℝ),
      q (toPart a) (toPart b)=(H : WithTop ℝ) → 0<H →
      (∀s t,q (toPart a) (toPart s)≤(H : WithTop ℝ) → q (toPart a) (toPart t)≤(H : WithTop ℝ) →
        (q (toPart s) (toPart t)<(H : WithTop ℝ) ↔
          StateDirSCC (outerStateGraph D cert hmst) (fun e => (outerStateGraph D cert hmst).len e<H) s t)) ∧
      (∃P : ℝ→Prop,P 0 ∧ (∀{a c},a≤c → P c → P a) ∧ (∀w,P w → w≤2*H) ∧
        ∀s,q (toPart a) (toPart s)≤(H : WithTop ℝ) → ∀t,
          (StateDirSCC (outerStateGraph D cert hmst) (fun arc => P ((outerStateGraph D cert hmst).len arc)) s t ↔
            q (toPart s) (toPart t)≤(H : WithTop ℝ))) := by
    intro a b H hvalue hH
    by_cases same : global.terminals.partition.part (toPart a)=global.terminals.partition.part (toPart b)
    · obtain ⟨e,he,hheight,hgroup⟩ := outerGraftedForest_inner_query_origin threshold hthreshold cuts hcuts
        out (toPart a) (toPart b) H hH same hvalue
      let ox := (blockStateEquiv (outerRadialParams D cert hmst) e.original.1
        ((blockMultigraph _ e.original.1).u e.original.2.edge)).val
      have hxB : (outerRadialParams D cert hmst).blockOf ox=e.original.1 :=
        (blockStateEquiv _ e.original.1 ((blockMultigraph _ e.original.1).u e.original.2.edge)).property
      have hanchor : global.terminals.stateTerminal (index (.ord ox))=
          global.terminals.stateTerminal (index (state a)) := by
        change global.terminals.partition.part
          (outerBlockPart p index parts e.original.1 ((blockMultigraph _ e.original.1).u e.original.2.edge))=
          global.terminals.partition.part (toPart a)
        rw [←e.original.2.source_eq]
        exact hgroup
      obtain ⟨oa,ha,haB⟩ := outerGlobal_same_terminal_ordinary global.terminals e.original.1 ox hxB (state a) hanchor
      have ordinary : ∀s,q (toPart a) (toPart s)≤(H : WithTop ℝ) →
          ∃os,state s=.ord os ∧ (outerRadialParams D cert hmst).blockOf os=e.original.1 := by
        intro s hs
        have hbound : q (parts.part (index (.ord oa))) (toPart s)≤(e.lower : WithTop ℝ) := by
          simpa only [toPart,ha,hheight] using hs
        have hsame := outerGraftedForest_inner_boundary_component threshold hthreshold cuts hcuts out e oa haB
          (parts.part (index (.ord oa))) (toPart s) rfl hbound
        exact outerGlobal_same_terminal_ordinary global.terminals e.original.1 oa haB (state s) hsame
      obtain ⟨P,hzero,hdown,hbound,hP⟩ := outerGraftedForest_inner_weak_scc threshold hthreshold cuts hcuts out e he
      constructor
      · intro s t hs ht
        obtain ⟨os,hos,hosB⟩ := ordinary s hs
        have hc := outerGraftedForest_inner_strict_scc threshold hthreshold cuts hcuts out e he os hosB s t hos
        simpa only [q,toPart,state,hos,hheight] using hc
      · refine ⟨P,hzero,hdown,?_,?_⟩
        · intro w hw
          simpa only [hheight] using hbound w hw
        · intro s hs t
          obtain ⟨os,hos,hosB⟩ := ordinary s hs
          have hc := hP os hosB s t hos
          have hh : q (toPart s) (toPart t)≤(H : WithTop ℝ) ↔
              StateDirSCC (outerStateGraph D cert hmst) (fun arc => P ((outerStateGraph D cert hmst).len arc)) s t := by
            simpa only [q,toPart,state,hos,hheight] using hc
          exact hh.symm
    · obtain ⟨i,hi⟩ := outerGraftedForest_cross_query_class threshold hthreshold cuts hcuts out
        (toPart a) (toPart b) H hH same hvalue
      have href : q (toPart a) (toPart b)≤(p.support.grid.base i : WithTop ℝ) := by
        rw [hvalue,hi]
      have active : ∀s,q (toPart a) (toPart s)≤(H : WithTop ℝ) →
          IsOuterGlobActive D cert hmst (mkOuterGridCtxOf D cert hmst p.inputs)
            (2*p.support.grid.base i) (state s) := by
        intro s hs
        have hs' : q (toPart a) (toPart s)≤(p.support.grid.base i : WithTop ℝ) := by simpa only [hi] using hs
        exact outerGraftedForest_global_component_active threshold hthreshold cuts hcuts out i
          (state a) (state b) (state s) same href hs'
      constructor
      · intro s t hs ht
        have hc := outerGraftedForest_active_global_strict_scc threshold hthreshold cuts hcuts hcomplete out i s t (active s hs)
        simpa only [q,toPart,state,hi] using hc
      · refine ⟨(fun w => w<2*H),by linarith,?_,(fun _ h => h.le),?_⟩
        · intro a c hac hc
          exact hac.trans_lt hc
        · intro s hs t
          have hc := outerGraftedForest_active_global_weak_scc threshold hthreshold cuts hcuts hcomplete out i s t (active s hs)
          have hh : q (toPart s) (toPart t)≤(H : WithTop ℝ) ↔
              StateDirSCC (outerStateGraph D cert hmst) (fun arc => (outerStateGraph D cert hmst).len arc<2*H) s t := by
            simpa only [q,toPart,state,hi] using hc
          exact hh.symm
  refine ⟨?_,?_,?_⟩
  · exact outerGraftedForest_global_scc threshold hthreshold cuts hcuts hcomplete out
  · intro a b H hvalue hH s t hs ht
    exact (boundary a b H hvalue hH).1 s t hs ht
  · intro a b H hvalue hH
    exact (boundary a b H hvalue hH).2

theorem outerGraftedForest_pair_semantics (hcomplete : ∀e∈D.cutEdges,e∈cuts) :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀out : OuterGraftedForest global,
      PairBottleneckSemantics (outerStateGraph D cert hmst) out.expansion.result.forest out.expansion.result.height
        (fun s => out.expansion.result.terminalLeaf (parts.part (index ((outerStateEquiv D cert hmst).symm s)))) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  change ∀out : OuterGraftedForest global,_
  intro out
  exact (outerGraftedForest_weighted_pair_semantics threshold hthreshold cuts hcuts hcomplete out).toPair

end SSSP.Outer
