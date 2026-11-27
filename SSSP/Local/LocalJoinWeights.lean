import SSSP.Local.LocalJoinSemantics
import SSSP.Local.LocalTreeJoinRecords

/-! Nonnegative weights of the actual retained join-event records. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical

 theorem theta_nonnegative {G : PosGraph} (P : RadialParams G) (z : StateVertex P) :
    (0 : WithTop ℝ) ≤ theta P z := by
  have hi : (0 : WithTop ℝ) ≤ I_star P z := by
    unfold I_star
    apply Finset.le_inf
    intro pair _
    exact le_trans (by exact_mod_cast G.w_nonneg pair.1) (le_max_left _ _)
  exact hi.trans (le_max_left _ _)

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

theorem localJoinRecords_nonnegative {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (ht : ∀ z, threshold z = theta (localRadialParams G T D) z)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (hn : ∀ e ∈ trees, 0 ≤ e.2.2)
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    ∀ e ∈ (buildLocalJoinRecords G T D index threshold trees states cuts).val, 0 ≤ e.2.2 := by
  rintro ⟨a,b,w⟩ he
  rw [buildLocalJoinRecords_val] at he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨x,y,hm,_,_⟩ := (treeJoinRecord_mem G T D index trees a b w).mp he
    exact hn _ hm
  · obtain ⟨z,_,hw,_,_⟩ := (thetaJoinRecord_mem G T D index threshold states a b w).mp he
    have hz := theta_nonnegative (localRadialParams G T D) z
    rw [← ht z,hw] at hz
    exact_mod_cast hz
  · rw [buildCorridorJoinRecords_val,List.mem_map] at he
    obtain ⟨edge,_,he⟩ := he
    have hw : (reducedGraph G T).w edge = w := congrArg (fun r : LocalJoinRecord k => r.2.2) he
    exact hw ▸ (reducedGraph G T).w_nonneg edge

 theorem blockTreeRecords_nonnegative {H : PosGraph} (P : RadialParams H)
    (embed : ∀ B, Fin (blockMultigraph P B).n → StateVertex P)
    (blocks : List (Fin P.numBlocks)) :
    ∀ e ∈ (buildAllBlockTreeRecords P embed blocks).val, 0 ≤ e.2.2 := by
  rintro ⟨x,y,w⟩ he
  obtain ⟨B,_,edge,_,_,_,hw⟩ := (buildAllBlockTreeRecords_mem P embed blocks x y w).mp he
  exact hw ▸ (blockMultigraph P B).w_nonneg edge

end SSSP.Local
