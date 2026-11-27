import SSSP.Local.StoredReducedTreeSelection
import SSSP.Local.RetainedOwnerConstructionData
import SSSP.Local.StoredLocalRadialConstruction
import SSSP.Local.StoredLocalCase

/-! The general local prefix recovers the reduced MST from retained original
membership flags and passes those returned IDs to every owner-construction stage.
Graph-identification casts transport only erased certificates and returned data. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}

structure RetainedLocalOwnerData (G : PosGraph) (T : SpanningTree G.toMultigraph) where
  owners : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)
  decomp_eq : owners.decomp=mkOwnerDecomp (reducedGraph G T) (reducedSpanningTree G T)
    (localB G.n) (one_le_pow₀ (L_ge_one G.n))

theorem RetainedLocalOwnerData.owner_eq (out : RetainedLocalOwnerData G T) (v : Fin (reducedGraph G T).n) :
    out.owners.assignment.owner v=out.owners.decomp.owner v :=congrFun out.owners.owner_eq v

theorem RetainedLocalOwnerData.pivots (out : RetainedLocalOwnerData G T) (v : Fin (reducedGraph G T).n) :
    v∈out.owners.pivotVertices ↔v∈pivotSetA (reducedGraph G T) (reducedSpanningTree G T) (localB G.n) :=by
  rw [out.owners.pivotVertices_mem,out.decomp_eq]
  rfl

theorem RetainedLocalOwnerData.cuts_complete (out : RetainedLocalOwnerData G T) (e : Fin (reducedGraph G T).m) :
    e∈out.owners.assignment.cutList ↔e∈out.owners.decomp.cutEdges :=by
  rw [←List.mem_toFinset,out.owners.assignment.cutList_spec,out.decomp_eq]
  rfl

private noncomputable def transportReducedOwnerRun (H : PosGraph) (h : H=reducedGraph G T)
    (run : Comp (OwnerConstructionData H (h.symm ▸reducedSpanningTree G T) (localB G.n))) :
    Comp (OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :=by
  subst H
  exact run

private theorem transportReducedOwnerRun_cost (H : PosGraph) (h : H=reducedGraph G T)
    (run : Comp (OwnerConstructionData H (h.symm ▸reducedSpanningTree G T) (localB G.n))) :
    (transportReducedOwnerRun H h run).cost=run.cost :=by
  subst H
  rfl

private noncomputable def buildOwnersWithBlockWord (H : PosGraph) (h : H=reducedGraph G T)
    (block : ℕ) (hblock : block=localB G.n) (positive : 1≤block)
    (edges : List (Fin H.m)) (hnodup : edges.Nodup)
    (hspec : edges.toFinset=(h.symm ▸reducedSpanningTree G T).edges) :
    Comp (OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)) :=by
  let actual:=buildRetainedOwnerConstructionData H (h.symm ▸reducedSpanningTree G T)
    block positive edges hnodup hspec
  let indexed : Comp (OwnerConstructionData H (h.symm ▸reducedSpanningTree G T) (localB G.n)) :=
    hblock ▸actual
  exact transportReducedOwnerRun H h indexed

private theorem buildOwnersWithBlockWord_cost (H : PosGraph) (h : H=reducedGraph G T)
    (block : ℕ) (hblock : block=localB G.n) (positive : 1≤block)
    (edges : List (Fin H.m)) (hnodup : edges.Nodup)
    (hspec : edges.toFinset=(h.symm ▸reducedSpanningTree G T).edges) :
    (buildOwnersWithBlockWord H h block hblock positive edges hnodup hspec).cost≤800*H.n :=by
  subst block
  unfold buildOwnersWithBlockWord
  rw [transportReducedOwnerRun_cost]
  exact buildRetainedOwnerConstructionData_cost _ _ _ _ _ _ _

private theorem buildOwnersWithBlockWord_decomp (H : PosGraph) (h : H=reducedGraph G T)
    (block : ℕ) (hblock : block=localB G.n) (positive : 1≤block)
    (edges : List (Fin H.m)) (hnodup : edges.Nodup)
    (hspec : edges.toFinset=(h.symm ▸reducedSpanningTree G T).edges) :
    (buildOwnersWithBlockWord H h block hblock positive edges hnodup hspec).val.decomp=
      mkOwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)
        (one_le_pow₀ (L_ge_one G.n)) :=by
  subst block
  subst H
  exact buildRetainedOwnerConstructionData_decomp _ _ _ positive edges hnodup hspec

/-- Compute the block-size word and pass that returned register to the retained
owner algorithm. The equality transports only the dependent result index. -/
noncomputable def buildRetainedLocalOwnerDataFromEdges (H : PosGraph) (h : H=reducedGraph G T)
    (edges : List (Fin H.m)) (hnodup : edges.Nodup)
    (hspec : edges.toFinset=(h.symm ▸reducedSpanningTree G T).edges) : Comp (RetainedLocalOwnerData G T) :=by
  let setup:=Comp.invoke fun _=>buildStoredLocalCase G.n
  have hb : 1≤setup.val.blockSize :=by
    rw [setup.val.blockSize_eq]
    exact one_le_pow₀ (L_ge_one G.n)
  let result:=Comp.invoke fun _=>buildOwnersWithBlockWord H h setup.val.blockSize
    setup.val.blockSize_eq hb edges hnodup hspec
  have hd:=buildOwnersWithBlockWord_decomp H h setup.val.blockSize
    setup.val.blockSize_eq hb edges hnodup hspec
  exact ⟨⟨result.val,hd⟩,setup.trace++result.trace⟩

theorem buildRetainedLocalOwnerDataFromEdges_cost (H : PosGraph) (h : H=reducedGraph G T)
    (edges : List (Fin H.m)) (hnodup : edges.Nodup)
    (hspec : edges.toFinset=(h.symm ▸reducedSpanningTree G T).edges) :
    (buildRetainedLocalOwnerDataFromEdges H h edges hnodup hspec).cost≤3000*H.n :=by
  have hn : H.n=G.n :=by rw [h];rfl
  have positive:=G.n_pos
  have setupBound:=buildStoredLocalCase_cost G.n
  let setup:=Comp.invoke fun _=>buildStoredLocalCase G.n
  have hb : 1≤setup.val.blockSize :=by
    rw [setup.val.blockSize_eq]
    exact one_le_pow₀ (L_ge_one G.n)
  have ownerBound:=buildOwnersWithBlockWord_cost H h setup.val.blockSize setup.val.blockSize_eq hb edges hnodup hspec
  unfold buildRetainedLocalOwnerDataFromEdges
  simp only [Comp.cost,List.length_append]
  change setup.cost+(Comp.invoke fun _=>buildOwnersWithBlockWord H h setup.val.blockSize
    setup.val.blockSize_eq hb edges hnodup hspec).cost≤_
  have ownerCost : (Comp.invoke fun _=>buildOwnersWithBlockWord H h setup.val.blockSize
    setup.val.blockSize_eq hb edges hnodup hspec).cost=1+
      (buildOwnersWithBlockWord H h setup.val.blockSize setup.val.blockSize_eq hb edges hnodup hspec).cost :=Comp.invoke_cost _
  have setupCost : setup.cost=1+(buildStoredLocalCase G.n).cost :=Comp.invoke_cost _

  omega

noncomputable def buildRetainedLocalOwnerData (data : StoredReducedGraph T) (flags : Fin G.m→Bool)
    (hflags : ∀e,flags e=true ↔e∈T.edges) : Comp (RetainedLocalOwnerData G T) :=
  Comp.bind (buildStoredReducedTreeSelection data flags hflags) fun selected =>
    buildRetainedLocalOwnerDataFromEdges data.graph data.canonical_graph selected.selected selected.nodup selected.spec

theorem buildRetainedLocalOwnerData_cost (data : StoredReducedGraph T) (flags : Fin G.m→Bool)
    (hflags : ∀e,flags e=true ↔e∈T.edges) :
    (buildRetainedLocalOwnerData data flags hflags).cost≤4*data.graph.m+3000*G.n :=by
  rw [buildRetainedLocalOwnerData,Comp.bind_cost']
  have hs :=buildStoredReducedTreeSelection_cost data flags hflags
  have ho :=buildRetainedLocalOwnerDataFromEdges_cost data.graph data.canonical_graph
    (buildStoredReducedTreeSelection data flags hflags).val.selected
    (buildStoredReducedTreeSelection data flags hflags).val.nodup
    (buildStoredReducedTreeSelection data flags hflags).val.spec
  rw [data.n_eq] at ho
  omega
end SSSP.Local
