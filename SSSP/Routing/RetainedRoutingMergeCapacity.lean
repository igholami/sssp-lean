import SSSP.Routing.RetainedRoutingMergeCore
import SSSP.Routing.RetainedRoutingUFUnionAnalysis

/-! Erased refinement of the explicit capacity guard. Valid Kruskal executions
can later prove this fallback unused; the implementation remains total. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingMergeStep_capacity {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) {E : Finset (Sym2 (Fin r))}
    (inv : SLInv E reference.uf) (u v : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count)
    (merged : (state.uf.unite u v).val.merged=true)
    (full : ¬state.selectedCount<state.nodeBase) :
    RoutingMergeCoreRefines (state.step u v weight band row).val
      {reference with uf:=(slUnion reference.uf u v).val.2.2.2} :=by
  obtain ⟨typed,same⟩:=core.uf
  have newUF:=RoutingUFColumns.unite_refines typed inv u v
  rw [same] at newUF
  have actual : (state.step u v weight band row).val=
      state.withUF (state.uf.unite u v).val.current (RoutingUFColumns.unite_spans _ _ _) :=by
    unfold RoutingMergeColumns.step
    simp only [Comp.invoke_val,Comp.emit_val,merged,↓reduceIte,↓reduceDIte,
      Comp.wordLt_val,decide_eq_true_eq,full,Comp.pure_val]
  rw [actual]
  exact ⟨newUF,core.componentNode,core.parent,core.weight,core.band,core.nextNode,core.count_le⟩

end SSSP.Routing
