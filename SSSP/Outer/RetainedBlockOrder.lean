import SSSP.Outer.OuterBottleneckSystem
import SSSP.Outer.CertifiedQuotient
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def retainedForwardBlockOrder : Comp (List (Fin (augNumBlocks D cert hmst))) :=
  Comp.bind (certifiedForwardQuotient D cert hmst) fun Q =>
    Eq.mp (congrArg (fun R : Digraph => Comp (List (Fin R.k))) Q.property)
      (topoSortDAG Q.val (Eq.mpr (congrArg Digraph.IsDAG Q.property) (builtOuterQuotient_isDAG D cert hmst)))
noncomputable def retainedReverseBlockOrder : Comp (List (Fin (augNumBlocks D cert hmst))) :=
  Comp.bind (certifiedReverseQuotient D cert hmst) fun Q =>
    Eq.mp (congrArg (fun R : Digraph => Comp (List (Fin R.k))) Q.property)
      (topoSortDAG Q.val (Eq.mpr (congrArg Digraph.IsDAG Q.property) (builtOuterReverseQuotient_isDAG D cert hmst)))

@[simp] theorem retainedForwardBlockOrder_val :
    (retainedForwardBlockOrder D cert hmst).val = (forwardOuterBlockOrder D cert hmst).val := by rfl
@[simp] theorem retainedReverseBlockOrder_val :
    (retainedReverseBlockOrder D cert hmst).val = (reverseOuterBlockOrder D cert hmst).val := by rfl
@[simp] theorem retainedForwardBlockOrder_cost :
    (retainedForwardBlockOrder D cert hmst).cost = (buildOuterQuotient D cert hmst false).cost + (forwardOuterBlockOrder D cert hmst).cost := by
  exact Comp.bind_cost' _ _
@[simp] theorem retainedReverseBlockOrder_cost :
    (retainedReverseBlockOrder D cert hmst).cost = (buildOuterQuotient D cert hmst true).cost + (reverseOuterBlockOrder D cert hmst).cost := by
  exact Comp.bind_cost' _ _
end SSSP.Outer
