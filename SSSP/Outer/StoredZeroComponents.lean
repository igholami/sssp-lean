import SSSP.Outer.ZeroContractionCore
import SSSP.Primitives.GraphComponentLabels
import SSSP.Primitives.BoundedDedup

/-! Zero-component labels obtained from an actual weight scan and retained
component arrays. This stage uses the checked union-find work bound; it does not
claim the paper's sharper linear BFS contraction bound. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def filterStoredZeroEdges (G : Multigraph) : List (Fin G.m) → Comp (List (Fin G.m))
  | [] => Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight =>
    Comp.bind (Comp.realLe weight 0) fun keep =>
    Comp.bind (Comp.emit .branch keep) fun keep =>
    Comp.bind (filterStoredZeroEdges G rest) fun tail =>
      if keep then Comp.emit .arrayWrite (e::tail) else Comp.pure tail

theorem filterStoredZeroEdges_val (G : Multigraph) (edges : List (Fin G.m)) :
    (filterStoredZeroEdges G edges).val=edges.filter (fun e => decide (G.w e=0)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [filterStoredZeroEdges,Comp.bind_val',Comp.emit_val,Comp.realLe,List.filter_cons]
    by_cases hz : G.w e=0
    · simp [hz,Comp.emit_val,ih]
    · have hp : 0<G.w e := lt_of_le_of_ne (G.w_nonneg e) (Ne.symm hz)
      simp [hz,not_le_of_gt hp,Comp.emit_val,Comp.pure_val,ih]

theorem filterStoredZeroEdges_cost (G : Multigraph) (edges : List (Fin G.m)) :
    (filterStoredZeroEdges G edges).cost≤4*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [filterStoredZeroEdges,Comp.bind_cost',Comp.bind_val',Comp.emit_val,
      Comp.emit_cost,Comp.realLe]
    by_cases h : G.w e≤0
    all_goals simp only [h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Comp.emit_val,Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

theorem zeroEdges_reachable_iff (G : Multigraph) (edges : List (Fin G.m))
    (he : ∀e,e∈edges ↔ G.w e=0) (u v : Fin G.n) :
    ReachableIn G edges.toFinset u v ↔ SameZeroComp G u v := by
  constructor
  · rintro ⟨p,hp⟩
    induction p with
    | nil => exact sameZeroComp_refl G _
    | cons e hstep rest ih =>
      exact Relation.ReflTransGen.head ⟨e,hstep,(he e).mp (List.mem_toFinset.mp hp.1)⟩ (ih hp.2)
  · intro h
    induction h with
    | refl => exact reachableIn_refl _ _
    | tail hab hstep ih =>
      obtain ⟨e,hs,hw⟩ := hstep
      exact reachableIn_trans ih (reachableIn_of_edge (List.mem_toFinset.mpr ((he e).mpr hw)) hs)

structure StoredZeroComponents (G : Multigraph) where
  representative : Fin G.n → Fin G.n
  representatives : List (Fin G.n)
  nodup : representatives.Nodup
  member_iff : ∀v,v∈representatives ↔ representative v=v
  representative_mem : ∀v,representative v∈representatives
  related : ∀v,SameZeroComp G v (representative v)
  same_iff : ∀u v,representative u=representative v ↔ SameZeroComp G u v
  least : ∀u v,SameZeroComp G u v → representative u≤v

noncomputable def buildStoredZeroComponents (G : Multigraph) : Comp (StoredZeroComponents G) :=
  let edges := filterStoredZeroEdges G (List.finRange G.m)
  let components := buildGraphComponentData G edges.val
  have he : ∀e,e∈edges.val ↔ G.w e=0 := by
    intro e
    simp only [edges,filterStoredZeroEdges_val,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  { val :=
      { representative := components.val.representative
        representatives := components.val.representatives
        nodup := components.val.representatives_nodup
        member_iff := components.val.representatives_mem
        representative_mem := components.val.representative_mem
        related := fun v => (zeroEdges_reachable_iff G edges.val he v _).mp (components.val.related v)
        same_iff := fun u v => (components.val.same_iff u v).trans (zeroEdges_reachable_iff G edges.val he u v)
        least := fun u v h => components.val.least u v ((zeroEdges_reachable_iff G edges.val he u v).mpr h) }
    trace := edges.trace++components.trace }

theorem buildStoredZeroComponents_cost (G : Multigraph) (hn : 1≤G.n) :
    ((buildStoredZeroComponents G).cost : ℝ) ≤ 124*(G.m : ℝ)+120*(G.n : ℝ)*tau G.n := by
  let edges := filterStoredZeroEdges G (List.finRange G.m)
  have he := filterStoredZeroEdges_cost G (List.finRange G.m)
  rw [List.length_finRange] at he
  have heR : ((filterStoredZeroEdges G (List.finRange G.m)).cost : ℝ) ≤ 4*(G.m : ℝ) := by exact_mod_cast he
  have hl : edges.val.length≤G.m := by
    rw [filterStoredZeroEdges_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := G.m))
  have hlR : (edges.val.length : ℝ)≤(G.m : ℝ) := by exact_mod_cast hl
  have hc := buildGraphComponentData_cost G hn edges.val
  have hs : ((buildStoredZeroComponents G).cost : ℝ) =
      (edges.cost : ℝ)+((buildGraphComponentData G edges.val).cost : ℝ) := by
    unfold buildStoredZeroComponents
    simp only [Comp.cost,List.length_append,Nat.cast_add]
    rfl
  rw [hs]
  dsimp only [edges] at *
  nlinarith

end SSSP.Outer
