import SSSP.Auxiliary.StoredPreprocessingEdges
import SSSP.Auxiliary.PhysicalOwnerPreprocessing
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  {data : AuxEdgeTables D cert} (store : AuxGraphStorage D cert data)

noncomputable def buildStoredGraphPieceComponents (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, lower v = auxr D cert v) (hu : ∀ v, upper v = auxR D cert v) :
    Comp (AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert)) :=
  Comp.bind (buildStoredGraphPieceEdges store lower upper hl hu) fun edges =>
    Comp.bind (buildStoredGraphComponents (auxGraph D cert).toMultigraph store.retainedMultigraph store.retainedMultigraph_eq edges.val) fun data =>
      Comp.pure ⟨edges.val,edges.property.1,edges.property.2,data,
        graphComponentRepresentative_eq D cert edges.val edges.property.2 data⟩

noncomputable def buildStoredPhysicalGraphPieceRuntime
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v) :
 Comp (PhysicalGraphPieceRuntime D cert) :=
 Comp.bind (buildStoredGraphPieceComponents store lower upper hl hu) fun components =>
 Comp.bind (buildPieceRanges D cert components lower upper hl hu) fun ranges =>
 Comp.bind (buildCompanionPieceRanges D cert components rawLower rawUpper hrl hru) fun rawRanges =>
 Comp.bind (buildSharedPhysicalPieceGrids components rawRanges) fun grids =>
 Comp.pure ⟨lower,upper,rawLower,rawUpper,hl,hu,hrl,hru,components,ranges,rawRanges,grids⟩

noncomputable def buildStoredRadiusTraversal
 (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert)) (ranges : PieceRangeData D cert C) :
 Comp (RadiusTraversal C) :=
 Comp.bind (buildStoredEdgeNetwork (auxGraph D cert).toMultigraph store.retainedMultigraph store.retainedMultigraph_eq C.edges) fun network =>
 Comp.bind (buildRadiusSeeds C ranges) fun seeds =>
 Comp.bind (buildSeededParents network.graph seeds.vertices (RadiusSeedData.cover C seeds network)) fun forest =>
 Comp.bind (buildParentOrder forest.parent forest.acyclic.choose
   (fun v p hp => (forest.acyclic.choose_spec v p hp).2)) fun order =>
 Comp.pure ⟨network,seeds,forest,order⟩

noncomputable def buildStoredPhysicalRadiusRuntime (data : PhysicalGraphPieceRuntime D cert) :
 Comp (PhysicalRadiusRuntime data) :=
 Comp.bind (buildStoredRadiusTraversal store data.components data.ranges) fun traversal =>
 let jumpRun := physicalRadiusSearchJump D.h
 Comp.bind (⟨⟨jumpRun.val,physicalRadiusSearchJump_correct D.h⟩,jumpRun.trace⟩ :
   Comp {j : ℕ // j=Nat.clog 2 (16*D.h+2)}) fun jump =>
 let indices := buildPhysicalRadiusFingerCache data traversal jump.val
 {val := ⟨traversal,indices.val,buildPhysicalRadiusFingerCache_correct data traversal jump.val jump.property⟩,
  trace := indices.trace}

noncomputable def buildStoredPhysicalAtomComponents (width : Fin (auxGraph D cert).n → ℝ)
 (hw : ∀v,v≠auxRoot D cert → width v=qVal D cert v) :
 Comp {C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert) //
   C.edges=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert))} :=
 Comp.bind (buildStoredPhysicalAtomEdges store width hw) fun es =>
 Comp.bind (buildStoredGraphComponents (auxGraph D cert).toMultigraph store.retainedMultigraph store.retainedMultigraph_eq es.val) fun components =>
 Comp.pure ⟨⟨es.val,es.property.1,es.property.2.1,components,
   atomComponentRepresentative_eq D cert es.val es.property.2.1 components⟩,es.property.2.2⟩

noncomputable def buildStoredPhysicalAtomRuntime
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v) :
 Comp (PhysicalAtomRuntime (D := D) (cert := cert)) :=
 Comp.bind (buildStoredPhysicalGraphPieceRuntime store lower upper rawLower rawUpper hl hu hrl hru) fun radii =>
 Comp.bind (buildStoredPhysicalRadiusRuntime store radii) fun classification =>
 Comp.bind (buildPhysicalRadiusValueCache radii classification) fun values =>
 Comp.bind (buildStoredPhysicalAtomComponents store (fun v=>(values.lookup v).width)
   (fun v hv=>(values.lookup v).width_spec hv)) fun components =>
 Comp.pure ⟨radii,classification,values,components.val,components.property⟩

noncomputable def buildStoredTreePieceRuntime
 (graph : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v) :
 Comp (TreePieceRuntime (D := D) (cert := cert)) :=
 Comp.bind (buildTreePieceEdgeList D cert flags flags_spec graph.edges graph.edges_spec graph.edges_nodup) fun edges =>
 Comp.bind (buildStoredGraphComponents (auxGraph D cert).toMultigraph store.retainedMultigraph store.retainedMultigraph_eq edges.val) fun components =>
 Comp.bind (buildTreePieceRootCache components edges.property.2 depth hdepth) fun roots =>
 Comp.pure ⟨edges.val,edges.property.1,edges.property.2,components,roots⟩

noncomputable def buildStoredPhysicalOwnerPreprocessing (hmst : T.IsMST)
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v)
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v)
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 Comp (PhysicalOwnerPreprocessing (D := D) (cert := cert)) :=
 Comp.bind (buildStoredPhysicalAtomRuntime store lower upper rawLower rawUpper hl hu hrl hru) fun atoms =>
 Comp.bind (buildStoredTreePieceRuntime store atoms.radii.components flags flags_spec depth hdepth) fun treePieces =>
 Comp.bind (buildAtomCatalog atoms.components hmst) fun catalog =>
 Comp.bind (buildAtomVertexPacking atoms.components) fun vertices =>
 Comp.bind (buildAtomEdgeBuckets atoms.components atoms.ordered) fun edgeBuckets =>
 Comp.bind (buildPhysicalOwnerExitIndex atoms) fun exitIndex =>
 Comp.bind (buildOwnerPreorderFromParents parent hparent) fun preorder =>
 Comp.bind (buildOwnerAtomPreorder catalog preorder) fun atomPreorder =>
 Comp.pure ⟨atoms,treePieces,catalog,vertices,edgeBuckets,exitIndex,preorder,atomPreorder⟩

theorem buildStoredPhysicalOwnerPreprocessing_eq (hmst : T.IsMST)
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v)
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v)
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 buildStoredPhysicalOwnerPreprocessing store hmst lower upper rawLower rawUpper hl hu hrl hru
   flags flags_spec depth hdepth parent hparent =
 buildPhysicalOwnerPreprocessing hmst lower upper rawLower rawUpper hl hu hrl hru
   flags flags_spec depth hdepth parent hparent := by
 simp only [buildStoredPhysicalOwnerPreprocessing,buildPhysicalOwnerPreprocessing,
   buildStoredPhysicalAtomRuntime,buildPhysicalAtomRuntime,
   buildStoredPhysicalGraphPieceRuntime,buildPhysicalGraphPieceRuntime,
   buildStoredGraphPieceComponents,buildGraphPieceComponents,
   buildStoredGraphPieceEdges_eq,buildStoredGraphComponents_eq,
   buildStoredPhysicalRadiusRuntime,buildPhysicalRadiusRuntime,
   buildStoredRadiusTraversal,buildRadiusTraversal,buildStoredEdgeNetwork_eq,
   buildStoredPhysicalAtomComponents,buildPhysicalAtomComponents,buildStoredPhysicalAtomEdges_eq,
   buildStoredTreePieceRuntime,buildTreePieceRuntime]
 have hcomp : ∀es, buildStoredGraphComponents (auxGraph D cert).toMultigraph
     store.retainedMultigraph store.retainedMultigraph_eq es =
     buildGraphComponentData (auxGraph D cert).toMultigraph es := by
   intro es
   exact buildStoredGraphComponents_eq _ _ _ es
 have hnet : ∀es, buildStoredEdgeNetwork (auxGraph D cert).toMultigraph
     store.retainedMultigraph store.retainedMultigraph_eq es =
     buildEdgeSearchNetwork (auxGraph D cert).toMultigraph es := by
   intro es
   exact buildStoredEdgeNetwork_eq _ _ _ es
 simp only [hcomp,hnet]
theorem buildStoredPhysicalOwnerPreprocessing_cost (hmst : T.IsMST)
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v)
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v)
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 ((buildStoredPhysicalOwnerPreprocessing store hmst lower upper rawLower rawUpper hl hu hrl hru flags flags_spec depth hdepth parent hparent).cost : ℝ) ≤
 605*(((auxGraph D cert).m : ℝ)+(auxGraph D cert).n*tau (auxGraph D cert).n)+
 (87+(physicalRadiusFingerCharge (Nat.clog 2 (16*D.h+2)) : ℝ))*(auxGraph D cert).n+
 8*Nat.clog 2 (16*D.h+2)+10 := by
 rw [buildStoredPhysicalOwnerPreprocessing_eq]
 exact buildPhysicalOwnerPreprocessing_cost hmst lower upper rawLower rawUpper hl hu hrl hru flags flags_spec depth hdepth parent hparent
end SSSP.Auxiliary
