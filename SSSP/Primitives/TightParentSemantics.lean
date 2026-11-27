import SSSP.Primitives.TightParentConstruction

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

theorem storedTightGraph_reachable (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ)
    (hd : ∀ v, (labels v : WithTop ℝ) = G.dist s v)
    (v : Fin G.n) (hv : G.Reachable s v) :
    (storedTightGraph G labels).Reachable s v := by
  let graph := storedTightGraph G labels
  obtain ⟨d,he,_,⟨p,hp⟩,_⟩ := G.dist_eq_coe_of_reachable hv
  have hwalk : ∀ {a b : Fin G.n} (w : G.Walk a b),
      G.dist s a + (w.len : WithTop ℝ) = G.dist s b → graph.Reachable a b := by
    intro a b w
    induction w with
    | nil a => intro _; exact ⟨Digraph.Walk.nil (G := graph) a⟩
    | @cons a y z e hstep rest ih =>
      intro htight
      have hstep_tight : G.dist s a + (G.w e : WithTop ℝ) = G.dist s y := by
        apply le_antisymm
        · have hle_z : G.dist s z ≤ G.dist s y + (rest.len : WithTop ℝ) :=
            (G.dist_triangle s y z).trans (add_le_add_right (G.dist_le_walk rest) _)
          rw [← htight] at hle_z
          simp only [Multigraph.Walk.len,WithTop.coe_add] at hle_z
          rw [← hd a,← hd y] at hle_z ⊢
          simp only [← WithTop.coe_add,WithTop.coe_le_coe] at hle_z ⊢
          linarith
        · exact G.dist_le_add_edge hstep
      have hrest : G.dist s y + (rest.len : WithTop ℝ) = G.dist s z := by
        rw [← hstep_tight,← htight]
        simp [Multigraph.Walk.len,add_assoc]
      obtain ⟨tail⟩ := ih hrest
      have heq : labels a + G.w e = labels y := by
        rw [← hd a,← hd y,← WithTop.coe_add] at hstep_tight
        exact WithTop.coe_inj.mp hstep_tight
      have hmem : y ∈ graph.adj a :=
        (storedTightGraph_adj G labels a y).mpr ⟨e,hstep,heq⟩
      exact ⟨.cons hmem tail⟩
  apply hwalk p
  rw [G.dist_self,hp,he]
  simp

theorem buildTightParents_complete (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ) (hd : ∀ v, (labels v : WithTop ℝ) = G.dist s v)
    (v : Fin G.n) (hv : G.Reachable s v) (hne : v ≠ s) :
    ∃ p e, (buildTightParents G s labels).val.2 v = some (p,e) := by
  let graph := storedTightGraph G labels
  have hr := storedTightGraph_reachable G s labels hd v hv
  have hb := bfs_correct graph s
  have hs := (hb.2.2.2.2.1 v hne).mpr hr
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hs
  have hproject := (buildTightParents_correct G s labels).1 v
  change ((buildTightParents G s labels).val.2 v).map Prod.fst = (bfs graph s).val.parent v at hproject
  rw [hp] at hproject
  cases he : (buildTightParents G s labels).val.2 v with
  | none => simp [he] at hproject
  | some pe => exact ⟨pe.1,pe.2,rfl⟩

theorem buildTightParents_rank (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ) :
    ∃ rank : Fin G.n → ℕ, ∀ v p,
      (buildTightParents G s labels).val.1.parent v = some p → rank p < rank v := by
  obtain ⟨rank,hr⟩ := (buildTightParents_correct G s labels).2.2.2
  refine ⟨rank,?_⟩
  intro v p hp
  have hproject := (buildTightParents_correct G s labels).1 v
  rw [hp] at hproject
  cases he : (buildTightParents G s labels).val.2 v with
  | none => simp [he] at hproject
  | some pe =>
    rw [he] at hproject
    have hpe : pe.1 = p := Option.some.inj hproject
    have h := hr v pe.1 pe.2 he
    simpa only [hpe] using h

end SSSP.Primitives
