import SSSP.Auxiliary.AuxStoredGraph
import SSSP.Auxiliary.PhysicalAtomRuntime
import SSSP.Primitives.StoredGraphBuilders
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  {data : AuxEdgeTables D cert} (store : AuxGraphStorage D cert data)

def storedAuxEdges : List (Fin (auxGraph D cert).m) :=
  store.edgeArray.size_eq ▸ List.finRange store.edgeArray.edges.size

theorem storedAuxEdges_eq : storedAuxEdges store=List.finRange (auxGraph D cert).m := by
  have h : ∀ (n m : ℕ) (hn : n=m), hn ▸ List.finRange n=List.finRange m := by
    intro n m hn
    subst m
    rfl
  exact h _ _ store.edgeArray.size_eq

noncomputable def buildStoredGraphPieceEdges
    (lower upper : Fin (auxGraph D cert).n→ℝ)
    (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v) :
    Comp {es : List (Fin (auxGraph D cert).m) // es.Nodup ∧es.toFinset=graphPieceEdgeSet D cert} := by
  let test := testGraphPieceEdge (auxRoot D cert) store.source store.target lower upper
  let run := scanPreprocessingEdges test (storedAuxEdges store)
  have he : run.val=(buildGraphPieceEdges D cert lower upper hl hu).val.val := by
    have hs : store.source=(auxGraph D cert).u := funext store.source_eq
    have ht : store.target=(auxGraph D cert).v := funext store.target_eq
    simp only [run,test,hs,ht,storedAuxEdges_eq,buildGraphPieceEdges]
    rfl
  have hp : run.val.Nodup ∧run.val.toFinset=graphPieceEdgeSet D cert := by
    rw [he]
    exact (buildGraphPieceEdges D cert lower upper hl hu).val.property
  exact {val := ⟨run.val,hp⟩,trace := run.trace}

theorem buildStoredGraphPieceEdges_eq
    (lower upper : Fin (auxGraph D cert).n→ℝ)
    (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v) :
    buildStoredGraphPieceEdges store lower upper hl hu=buildGraphPieceEdges D cert lower upper hl hu := by
  have hs : store.source=(auxGraph D cert).u := funext store.source_eq
  have ht : store.target=(auxGraph D cert).v := funext store.target_eq
  unfold buildStoredGraphPieceEdges buildGraphPieceEdges
  simp only [hs,ht,storedAuxEdges_eq]
  rfl

noncomputable def buildStoredPhysicalAtomEdges
    (width : Fin (auxGraph D cert).n→ℝ)
    (hw : ∀v,v≠auxRoot D cert→width v=qVal D cert v) :
    Comp {es : List (Fin (auxGraph D cert).m) // es.Nodup ∧es.toFinset=atomEdgeSet D cert ∧
      es=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert))} := by
  let test := testAtomEdge (auxRoot D cert) store.source store.target store.weight width
  let run := scanPreprocessingEdges test (storedAuxEdges store)
  have he : run.val=(buildPhysicalAtomEdges width hw).val.val := by
    have hs : store.source=(auxGraph D cert).u := funext store.source_eq
    have ht : store.target=(auxGraph D cert).v := funext store.target_eq
    have hw' : store.weight=(auxGraph D cert).w := funext store.weight_eq
    simp only [run,test,hs,ht,hw',storedAuxEdges_eq,buildPhysicalAtomEdges]
    rfl
  have hp : run.val.Nodup ∧run.val.toFinset=atomEdgeSet D cert ∧
      run.val=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert)) := by
    rw [he]
    exact (buildPhysicalAtomEdges width hw).val.property
  exact {val := ⟨run.val,hp⟩,trace := run.trace}

theorem buildStoredPhysicalAtomEdges_eq
    (width : Fin (auxGraph D cert).n→ℝ)
    (hw : ∀v,v≠auxRoot D cert→width v=qVal D cert v) :
    buildStoredPhysicalAtomEdges store width hw=buildPhysicalAtomEdges width hw := by
  have hs : store.source=(auxGraph D cert).u := funext store.source_eq
  have ht : store.target=(auxGraph D cert).v := funext store.target_eq
  have hw' : store.weight=(auxGraph D cert).w := funext store.weight_eq
  unfold buildStoredPhysicalAtomEdges buildPhysicalAtomEdges
  simp only [hs,ht,hw',storedAuxEdges_eq]
  rfl
end SSSP.Auxiliary
