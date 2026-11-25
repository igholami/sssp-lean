import SSSP.Outer.QuotientConstruction
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

noncomputable def certifiedForwardQuotient : Comp {Q : Digraph // Q = builtOuterQuotient D cert hmst} :=
  ⟨⟨(buildOuterQuotient D cert hmst false).val,rfl⟩,(buildOuterQuotient D cert hmst false).trace⟩
noncomputable def certifiedReverseQuotient : Comp {Q : Digraph // Q = builtOuterReverseQuotient D cert hmst} :=
  ⟨⟨(buildOuterQuotient D cert hmst true).val,rfl⟩,(buildOuterQuotient D cert hmst true).trace⟩

end SSSP.Outer
