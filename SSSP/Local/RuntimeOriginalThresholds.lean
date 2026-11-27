import SSSP.Local.RuntimeOriginalGraphView
import SSSP.Local.LocalLaminar

/-! Threshold connectivity is unchanged when the physical distance certificate
is transported from the reduced graph to the original graph. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : StateGraph (reducedGraph G T).toMultigraph)

def originalStateGraphWalkToReduced :
    ∀{x y},(reducedStateGraphToOriginal G T D).Walk x y → D.Walk x y
  | _,_,.nil x => @StateGraph.Walk.nil _ D x
  | _,_,.cons e hs hd rest =>
    @StateGraph.Walk.cons _ D _ _ _ e hs hd (originalStateGraphWalkToReduced rest)

theorem reducedStateGraphWalkToOriginal_all (pred : Fin D.M → Prop) :
    ∀{x y} (walk : D.Walk x y),
      @StateWalkAllArcs G.toMultigraph (reducedStateGraphToOriginal G T D) pred
        _ _ (reducedStateGraphWalkToOriginal G T D walk) ↔ StateWalkAllArcs pred walk
  | _,_,.nil _ => Iff.rfl
  | _,_,.cons e hs hd rest => by
    exact and_congr Iff.rfl (reducedStateGraphWalkToOriginal_all pred rest)

theorem originalStateGraphWalkToReduced_all (pred : Fin D.M → Prop) :
    ∀{x y} (walk : (reducedStateGraphToOriginal G T D).Walk x y),
      StateWalkAllArcs pred (originalStateGraphWalkToReduced G T D walk) ↔
        @StateWalkAllArcs G.toMultigraph (reducedStateGraphToOriginal G T D) pred _ _ walk
  | _,_,.nil _ => Iff.rfl
  | _,_,.cons e hs hd rest => by
    exact and_congr Iff.rfl (originalStateGraphWalkToReduced_all pred rest)

theorem reducedStateGraphToOriginal_scc_iff (pred : Fin D.M → Prop) (x y : Fin D.N) :
    StateDirSCC (reducedStateGraphToOriginal G T D) pred x y ↔ StateDirSCC D pred x y := by
  constructor
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    exact ⟨⟨originalStateGraphWalkToReduced G T D p,
      (originalStateGraphWalkToReduced_all G T D pred p).mpr hp⟩,
      ⟨originalStateGraphWalkToReduced G T D q,
      (originalStateGraphWalkToReduced_all G T D pred q).mpr hq⟩⟩
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    exact ⟨⟨reducedStateGraphWalkToOriginal G T D p,
      (reducedStateGraphWalkToOriginal_all G T D pred p).mpr hp⟩,
      ⟨reducedStateGraphWalkToOriginal G T D q,
      (reducedStateGraphWalkToOriginal_all G T D pred q).mpr hq⟩⟩

end SSSP.Local
