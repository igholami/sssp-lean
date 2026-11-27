import SSSP.Primitives.TightParentSemantics
import SSSP.Primitives.ScaledDistanceRecovery

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Tight-graph walks always project to physical walks, even when labels on
unreachable components are arbitrary. -/
theorem storedTightGraph_reachable_physical (G : Multigraph) (labels : Fin G.n → ℝ)
    {u v : Fin G.n} (h : (storedTightGraph G labels).Reachable u v) : G.Reachable u v := by
  let graph := storedTightGraph G labels
  have project : ∀ {a b : Fin graph.k}, graph.Walk a b → G.Reachable a b := by
    intro a b p
    induction p with
    | nil x => exact G.reachable_refl x
    | @cons x y z hxy rest ih =>
      obtain ⟨e,he,_⟩ := (storedTightGraph_adj G labels x y).mp hxy
      exact G.reachable_trans ⟨.cons e he (.nil y)⟩ ih
  obtain ⟨p⟩ := h
  exact project p

/-- Only labels in the source component need to be exact. -/
theorem storedTightGraph_reachable_of_component_labels (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ)
    (hd : ∀ v, G.Reachable s v → (labels v : WithTop ℝ) = G.dist s v)
    (v : Fin G.n) (hv : G.Reachable s v) :
    (storedTightGraph G labels).Reachable s v := by
  let graph := storedTightGraph G labels
  obtain ⟨d,he,_,⟨p,hp⟩,_⟩ := G.dist_eq_coe_of_reachable hv
  have hwalk : ∀ {a b : Fin G.n} (w : G.Walk a b), G.Reachable s a →
      G.dist s a + (w.len : WithTop ℝ) = G.dist s b → graph.Reachable a b := by
    intro a b w
    induction w with
    | nil a => intro _ _; exact ⟨Digraph.Walk.nil (G := graph) a⟩
    | @cons a y z e hstep rest ih =>
      intro hra htight
      have hry : G.Reachable s y := G.reachable_trans hra ⟨.cons e hstep (.nil y)⟩
      have hstep_tight : G.dist s a + (G.w e : WithTop ℝ) = G.dist s y := by
        apply le_antisymm
        · have hle_z : G.dist s z ≤ G.dist s y + (rest.len : WithTop ℝ) :=
            (G.dist_triangle s y z).trans (add_le_add_right (G.dist_le_walk rest) _)
          rw [← htight] at hle_z
          simp only [Multigraph.Walk.len,WithTop.coe_add] at hle_z
          rw [← hd a hra,← hd y hry] at hle_z ⊢
          simp only [← WithTop.coe_add,WithTop.coe_le_coe] at hle_z ⊢
          linarith
        · exact G.dist_le_add_edge hstep
      have hrest : G.dist s y + (rest.len : WithTop ℝ) = G.dist s z := by
        rw [← hstep_tight,← htight]
        simp [Multigraph.Walk.len,add_assoc]
      obtain ⟨tail⟩ := ih hry hrest
      have heq : labels a + G.w e = labels y := by
        rw [← hd a hra,← hd y hry,← WithTop.coe_add] at hstep_tight
        exact WithTop.coe_inj.mp hstep_tight
      exact ⟨.cons ((storedTightGraph_adj G labels a y).mpr ⟨e,hstep,heq⟩) tail⟩
  apply hwalk p (G.reachable_refl s)
  rw [G.dist_self,hp,he]
  simp

/-- Correct predecessor tree on the source component; other components may
contain arbitrary finite labels, since BFS never reaches them. -/
theorem buildTightParents_tree_of_component_labels (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ)
    (hd : ∀ v, G.Reachable s v → (labels v : WithTop ℝ) = G.dist s v) :
    G.IsShortestPathTree s (buildTightParents G s labels).val.2 := by
  let graph := storedTightGraph G labels
  let out := (buildTightParents G s labels).val
  have hc := buildTightParents_correct G s labels
  have hb := bfs_correct graph s
  have hreach : ∀ v, graph.Reachable s v ↔ G.Reachable s v := fun v =>
    ⟨storedTightGraph_reachable_physical G labels,
      storedTightGraph_reachable_of_component_labels G s labels hd v⟩
  have hproject : ∀ v, (out.2 v).map Prod.fst = (bfs graph s).val.parent v := hc.1
  have hsome : ∀ v, (out.2 v).isSome ↔ ((bfs graph s).val.parent v).isSome := by
    intro v
    rw [← hproject v]
    cases h : out.2 v <;> rfl
  refine ⟨hc.2.1,?_,?_,?_⟩
  · intro v hne
    rw [hsome v,(hb.2.2.2.2.1 v hne),hreach v]
  · intro v p e hp
    obtain ⟨hstep,htight⟩ := hc.2.2.1 v p e hp
    have hvne : v ≠ s := by intro h; subst v; rw [hc.2.1] at hp; cases hp
    have hvs : G.Reachable s v := (hreach v).mp
      ((hb.2.2.2.2.1 v hvne).mp ((hsome v).mp (by rw [hp]; trivial)))
    have hps : G.Reachable s p := G.reachable_trans hvs
      ⟨.cons e (G.edgeStep_symm hstep) (.nil p)⟩
    exact ⟨hstep,hps,by rw [← hd p hps,← hd v hvs,← WithTop.coe_add,htight]⟩
  · obtain ⟨rank,hr⟩ := hc.2.2.2
    refine ⟨fun v => if v=s then 0 else rank v+1,by simp,?_⟩
    intro v p e hp
    have hvs : v ≠ s := by intro h; subst v; rw [hc.2.1] at hp; cases hp
    have hlt := hr v p e hp
    by_cases hps : p=s
    · simp [hps,hvs]
    · simp only [if_neg hps,if_neg hvs]; omega

end SSSP.Primitives
