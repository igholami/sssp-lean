import SSSP.Outer.ShortestPaths
import SSSP.Outer.OwnerCoordinateHierarchy
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation SSSP.Auxiliary

/-- Positive-graph public pipeline with an explicit computed coordinate
provider for the actually returned owner decomposition and routing certificate.
Its remaining upstream contracts are a certified coordinate computation that also returns
the auxiliary edge tables, and a stored owner tree computation; the
OwnerPreparedCoordinates/OwnerActualWidthRows constructors instantiate the
owner scheduler portion from retained preprocessing and marker data. -/
noncomputable def positiveShortestPathsWithOwnerCoordinates (G : PosGraph) (s : Fin G.n)
    (coordinates : ∀ (T : SpanningTree G.toMultigraph) (hmst : T.IsMST)
      (D : OwnerDecomp G T ((L G.n)^64)) (cert : RouteCertificate (projectedPivotGraph D)),
      Comp (OwnerCoordinateOutput D cert))
    (trees : ∀ (T : SpanningTree G.toMultigraph) (D : OwnerDecomp G T ((L G.n)^64)),
      Comp (StoredOwnerTreeData D)) :
    LVComp (Fin G.n → ℝ) :=
  let mst:=buildMST G.toMultigraph G.connected G.n_pos
  let T:=mst.val
  let dec:=buildOwnerDecomp G T ((L G.n)^64) (one_le_pow₀ (L_ge_one G.n))
  let D:=dec.val
  LVComp.seq (LVComp.ofComp mst) fun _=>
    LVComp.seq (LVComp.ofComp dec) fun _=>
      LVComp.seq (nameRoutes (projectedPivotGraph D)) fun cert=>
        LVComp.ofComp (Comp.bind (trees T D) fun tree => Comp.bind
          (buildOuterHierarchyWithOwnerCoordinates D cert
            (buildMST_isMST G.toMultigraph G.connected G.n_pos) tree
            (coordinates T (buildMST_isMST G.toMultigraph G.connected G.n_pos) D cert))
          (evaluateOuter s))
end SSSP.Outer
