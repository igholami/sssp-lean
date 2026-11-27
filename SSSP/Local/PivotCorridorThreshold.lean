import SSSP.Local.PivotCorridorCompleteness

set_option autoImplicit false
namespace SSSP.Local.OwnerDecomp
open SSSP.Model SSSP.Primitives
open scoped Classical

def PivotCorridorReach {G : PosGraph} (edges : List (PivotCorridorEdge G))
    (threshold : ℝ) : Fin G.n → Fin G.n → Prop :=
  Relation.EqvGen fun x y => ∃ e ∈ edges, e.src = x ∧ e.dst = y ∧ e.weight ≤ threshold

/-- Exact weighted connectivity of the actual compressed pivot edges. -/
theorem collectPivotCorridors_threshold {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (vs : List (Fin G.n))
    (hvs : ∀ v, v ∈ vs ↔ v ∈ pivotSetA G T b)
    (p q : Fin G.n) (hp : p ∈ pivotSetA G T b) (hq : q ∈ pivotSetA G T b)
    (threshold : ℝ) (ht : 0 ≤ threshold) :
    PivotCorridorReach (collectPivotCorridors data vs).val threshold p q ↔ b_T T p q ≤ threshold := by
  constructor
  · clear hp hq
    intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨e,he,hs,hd,hw⟩ := hxy
      have hew := (collectPivotCorridors_endpoints data vs hvs e he).2.2.2
      rw [← hs,← hd,← hew]
      exact hw
    | refl x => simpa only [b_T_self] using ht
    | symm x y _ ih => rw [b_T_comm]; exact ih
    | trans x y z _ _ ih1 ih2 => exact (b_T_triangle T x y z).trans (max_le ih1 ih2)
  · have hgen : ∀ count (x y : Fin G.n), x ∈ pivotSetA G T b → y ∈ pivotSetA G T b →
        (treePath T x y).edges ≤ count → b_T T x y ≤ threshold →
        PivotCorridorReach (collectPivotCorridors data vs).val threshold x y := by
      intro count
      induction count with
      | zero =>
        intro x y hx hy hlen hdist
        by_cases he : x = y
        · subst y; exact Relation.EqvGen.refl x
        · cases hw : treePath T x y with
          | nil _ => exact False.elim (he rfl)
          | cons _ _ _ => rw [hw] at hlen; simp [Multigraph.Walk.edges] at hlen
      | succ count ih =>
        intro x y hx hy hlen hdist
        by_cases he : x = y
        · subst y; exact Relation.EqvGen.refl x
        · obtain ⟨z,hz,hcorr⟩ := exists_corridor_prefix G T hx hy he
          have hsplit := treePath_split T hz
          have hlenSplit : (treePath T x y).edges = (treePath T x z).edges + (treePath T z y).edges := by
            rw [← hsplit,walk_append_edges]
          have hpos : 1 ≤ (treePath T x z).edges := by
            cases hw : treePath T x z with
            | nil _ => exact False.elim (hcorr.2.2.1 rfl)
            | cons _ _ _ => simp [Multigraph.Walk.edges]
          have hleft : b_T T x z ≤ threshold := (b_T_le_of_mem_treePath T hz).1.trans hdist
          have hright : b_T T z y ≤ threshold := (b_T_le_of_mem_treePath T hz).2.trans hdist
          obtain ⟨e,hem,hor,hew⟩ := collectPivotCorridors_complete data vs hvs x z hcorr
          have hedgew : e.weight ≤ threshold := hew.trans_le hleft
          have hfirst : PivotCorridorReach (collectPivotCorridors data vs).val threshold x z := by
            rcases hor with ⟨hs,hd⟩ | ⟨hs,hd⟩
            · exact Relation.EqvGen.rel x z ⟨e,hem,hs,hd,hedgew⟩
            · exact Relation.EqvGen.symm z x (Relation.EqvGen.rel z x ⟨e,hem,hs,hd,hedgew⟩)
          exact Relation.EqvGen.trans x z y hfirst
            (ih z y hcorr.2.1 hy (by omega) hright)
    intro hdist
    exact hgen (treePath T p q).edges p q hp hq (le_refl _) hdist

end SSSP.Local.OwnerDecomp
