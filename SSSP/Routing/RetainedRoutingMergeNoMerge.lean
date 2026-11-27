import SSSP.Routing.RetainedRoutingMergeCore
import SSSP.Routing.RetainedRoutingUFUnionAnalysis

/-! Erased refinement of the no-merge branch; all runtime decisions are made
by the scalar union and retained Boolean register. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingMergeStep_noMerge {capacity r count : ℕ} {live : List (ScalarSpan capacity)}
    (state : RoutingMergeColumns capacity r live) (reference : KruskalState r)
    (core : RoutingMergeCoreRefines state reference) {E : Finset (Sym2 (Fin r))}
    (inv : SLInv E reference.uf) (u v : Fin r) (weight : ℝ) (band : ℕ) (row : Fin count)
    (noMerge : (state.uf.unite u v).val.merged=false) :
    RoutingMergeCoreRefines (state.step u v weight band row).val reference :=by
  obtain ⟨typed,same⟩:=core.uf
  have metadata:=RoutingUFColumns.unite_metadata typed u v
  rw [same] at metadata
  have oldMerged : (slUnion reference.uf u v).val.1=false :=by
    have first:=congrArg (fun triple : Bool×Fin r×Fin r=>triple.1) metadata
    exact first.symm.trans noMerge
  have oldSame:=(slUnion_spec inv u v).2.2.1 oldMerged
  have newUF:=RoutingUFColumns.unite_refines typed inv u v
  rw [same,oldSame] at newUF
  have actual : (state.step u v weight band row).val=
      state.withUF (state.uf.unite u v).val.current (RoutingUFColumns.unite_spans _ _ _) :=by
    unfold RoutingMergeColumns.step
    simp only [Comp.invoke_val,Comp.emit_val,noMerge,Bool.false_eq_true,↓reduceIte,Comp.pure_val]
  rw [actual]
  exact ⟨newUF,core.componentNode,core.parent,core.weight,core.band,core.nextNode,core.count_le⟩

end SSSP.Routing
