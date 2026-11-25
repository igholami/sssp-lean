import SSSP.Outer.OuterGeodesicLift
import SSSP.Primitives.DirectedAdjacency

set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

abbrev OuterArcRecord := AugState D cert hmst × AugState D cert hmst ×
  AugArcKind (outerPrunedGraph D cert hmst).m

noncomputable def isQuotientArc (r : OuterArcRecord D cert hmst) : Bool :=
  decide (r.2.2.isMacro = false ∧ augBlockOf D cert hmst r.1 ≠ augBlockOf D cert hmst r.2.1)

/-- Read each original arc once, keeping precisely nonmacro interblock arcs. -/
noncomputable def filterQuotientArcs : List (OuterArcRecord D cert hmst) →
    Comp (List (OuterArcRecord D cert hmst))
  | [] => Comp.pure []
  | r :: rs =>
      Comp.bind (Comp.emit .arrayRead r.2.2.isMacro) fun ism =>
        if ism then filterQuotientArcs rs
        else
          Comp.bind (Comp.emit .arrayRead (augBlockOf D cert hmst r.1)) fun x =>
          Comp.bind (Comp.emit .arrayRead (augBlockOf D cert hmst r.2.1)) fun y =>
          Comp.bind (Comp.emit .wordCmp (decide (x ≠ y))) fun keep =>
          if keep then
            Comp.bind (Comp.emit .arrayWrite r) fun r' =>
            Comp.bind (filterQuotientArcs rs) fun tail => Comp.pure (r' :: tail)
          else filterQuotientArcs rs

 theorem filterQuotientArcs_val (rs : List (OuterArcRecord D cert hmst)) :
    (filterQuotientArcs D cert hmst rs).val = rs.filter (isQuotientArc D cert hmst) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [filterQuotientArcs, Comp.bind_val', Comp.emit_val]
    cases h : r.2.2.isMacro <;>
      by_cases he : augBlockOf D cert hmst r.1 = augBlockOf D cert hmst r.2.1 <;>
        simp [h, he, isQuotientArc, ih, Comp.bind_val', Comp.emit_val]

 theorem filterQuotientArcs_cost (rs : List (OuterArcRecord D cert hmst)) :
    (filterQuotientArcs D cert hmst rs).cost ≤ 5 * rs.length := by
  induction rs with
  | nil => simp [filterQuotientArcs]
  | cons r rs ih =>
    simp only [filterQuotientArcs, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
    cases r.2.2.isMacro <;>
      by_cases he : augBlockOf D cert hmst r.1 = augBlockOf D cert hmst r.2.1 <;>
        simp [he, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.pure_cost] <;> omega

noncomputable def buildOuterQuotient (reverse : Bool := false) : Comp Digraph :=
  Comp.bind (filterQuotientArcs D cert hmst (outerArcList D cert hmst)) fun arcs =>
    if reverse then
      buildDirectedGraph (fun r => augBlockOf D cert hmst r.2.1)
        (fun r => augBlockOf D cert hmst r.1) arcs
    else
      buildDirectedGraph (fun r => augBlockOf D cert hmst r.1)
        (fun r => augBlockOf D cert hmst r.2.1) arcs

noncomputable def builtOuterQuotient : Digraph := (buildOuterQuotient D cert hmst false).val
noncomputable def builtOuterReverseQuotient : Digraph := (buildOuterQuotient D cert hmst true).val

theorem builtOuterQuotient_adj (B C : Fin (augNumBlocks D cert hmst)) :
    C ∈ (builtOuterQuotient D cert hmst).adj B ↔
      C ∈ (augBlockQuotientDigraph D cert hmst).adj B := by
  change C ∈ (buildDirectedAdjacency (fun r : OuterArcRecord D cert hmst => augBlockOf D cert hmst r.1)
    (fun r => augBlockOf D cert hmst r.2.1)
    (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val).val B ↔ _
  rw [filterQuotientArcs_val, buildDirectedAdjacency_mem, mem_augBlockQuotient_adj_iff]
  constructor
  · rintro ⟨⟨x, y, k⟩, hr, hx, hy⟩
    obtain ⟨hr, hfilter⟩ := List.mem_filter.mp hr
    have hcond := of_decide_eq_true hfilter
    dsimp [isQuotientArc] at hcond
    exact ⟨by simpa only [hx, hy] using hcond.2, x, y, k, hx, hy,
      (mem_outerArcList_iff D cert hmst x y k).mp hr, hcond.1⟩
  · rintro ⟨hne, x, y, k, hx, hy, harc, hnm⟩
    refine ⟨(x,y,k), List.mem_filter.mpr ⟨(mem_outerArcList_iff D cert hmst x y k).mpr harc, ?_⟩, hx, hy⟩
    apply decide_eq_true
    exact ⟨hnm, by simpa only [hx, hy] using hne⟩

 theorem buildOuterQuotient_cost (rev : Bool) :
    (buildOuterQuotient D cert hmst rev).cost ≤
      augNumBlocks D cert hmst + 9 * (outerArcList D cert hmst).length := by
  unfold buildOuterQuotient
  simp only [Comp.bind_cost']
  have hf := filterQuotientArcs_cost D cert hmst (outerArcList D cert hmst)
  have hl : (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val.length ≤
      (outerArcList D cert hmst).length := by
    rw [filterQuotientArcs_val]
    exact List.length_filter_le _ _
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, buildDirectedGraph_cost] <;> omega

theorem builtOuterQuotient_l_le :
    (builtOuterQuotient D cert hmst).l ≤ (outerArcList D cert hmst).length := by
  change (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val.length ≤ _
  rw [filterQuotientArcs_val]
  exact List.length_filter_le _ _

theorem builtOuterReverseQuotient_l_le :
    (builtOuterReverseQuotient D cert hmst).l ≤ (outerArcList D cert hmst).length := by
  change (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val.length ≤ _
  rw [filterQuotientArcs_val]
  exact List.length_filter_le _ _

noncomputable def builtQuotientWalkToCanonical :
    ∀ {x y : Fin (builtOuterQuotient D cert hmst).k},
      (builtOuterQuotient D cert hmst).Walk x y →
      (augBlockQuotientDigraph D cert hmst).Walk x y
  | _, _, .nil x => @Digraph.Walk.nil (augBlockQuotientDigraph D cert hmst) x
  | _, _, .cons he rest =>
      .cons ((builtOuterQuotient_adj D cert hmst _ _).mp he)
        (builtQuotientWalkToCanonical rest)

noncomputable def canonicalWalkToBuiltQuotient :
    ∀ {x y : Fin (augBlockQuotientDigraph D cert hmst).k},
      (augBlockQuotientDigraph D cert hmst).Walk x y →
      (builtOuterQuotient D cert hmst).Walk x y
  | _, _, .nil x => @Digraph.Walk.nil (builtOuterQuotient D cert hmst) x
  | _, _, .cons he rest =>
      .cons ((builtOuterQuotient_adj D cert hmst _ _).mpr he)
        (canonicalWalkToBuiltQuotient rest)

 theorem builtQuotientWalkToCanonical_edges {x y : Fin (builtOuterQuotient D cert hmst).k}
    (p : (builtOuterQuotient D cert hmst).Walk x y) :
    (builtQuotientWalkToCanonical D cert hmst p).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons he rest ih => simp only [builtQuotientWalkToCanonical, Digraph.Walk.edges, ih]

 theorem builtOuterQuotient_isDAG : (builtOuterQuotient D cert hmst).IsDAG := by
  intro v p
  exact (builtQuotientWalkToCanonical_edges D cert hmst p).symm.trans
    (augmentedBlockQuotient_isDAG D cert hmst v (builtQuotientWalkToCanonical D cert hmst p))

 theorem builtOuterQuotient_reachable_iff (B C : Fin (augNumBlocks D cert hmst)) :
    (builtOuterQuotient D cert hmst).Reachable B C ↔
      (augBlockQuotientDigraph D cert hmst).Reachable B C := by
  constructor
  · rintro ⟨p⟩; exact ⟨builtQuotientWalkToCanonical D cert hmst p⟩
  · rintro ⟨p⟩; exact ⟨canonicalWalkToBuiltQuotient D cert hmst p⟩

 theorem builtOuterReverseQuotient_adj (B C : Fin (augNumBlocks D cert hmst)) :
    C ∈ (builtOuterReverseQuotient D cert hmst).adj B ↔
      B ∈ (augBlockQuotientDigraph D cert hmst).adj C := by
  change C ∈ (buildDirectedAdjacency (fun r : OuterArcRecord D cert hmst => augBlockOf D cert hmst r.2.1)
    (fun r => augBlockOf D cert hmst r.1)
    (filterQuotientArcs D cert hmst (outerArcList D cert hmst)).val).val B ↔ _
  rw [filterQuotientArcs_val, buildDirectedAdjacency_mem, mem_augBlockQuotient_adj_iff]
  constructor
  · rintro ⟨⟨x, y, k⟩, hr, hy, hx⟩
    obtain ⟨hr, hfilter⟩ := List.mem_filter.mp hr
    have hcond := of_decide_eq_true hfilter
    dsimp [isQuotientArc] at hcond
    exact ⟨by simpa only [hx, hy] using hcond.2, x, y, k, hx, hy,
      (mem_outerArcList_iff D cert hmst x y k).mp hr, hcond.1⟩
  · rintro ⟨hne, x, y, k, hx, hy, harc, hnm⟩
    refine ⟨(x,y,k), List.mem_filter.mpr ⟨(mem_outerArcList_iff D cert hmst x y k).mpr harc, ?_⟩, hy, hx⟩
    apply decide_eq_true
    exact ⟨hnm, by simpa only [hx, hy] using hne⟩

private theorem digraph_edges_append {Q : Digraph} {x y z : Fin Q.k}
    (p : Q.Walk x y) (q : Q.Walk y z) : (p.append q).edges = p.edges + q.edges := by
  induction p with
  | nil => simp [Digraph.Walk.append, Digraph.Walk.edges]
  | cons h rest ih => simp [Digraph.Walk.append, Digraph.Walk.edges, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

noncomputable def reverseQuotientWalkToCanonical :
    ∀ {x y : Fin (builtOuterReverseQuotient D cert hmst).k},
      (builtOuterReverseQuotient D cert hmst).Walk x y →
      (augBlockQuotientDigraph D cert hmst).Walk y x
  | _, _, .nil x => @Digraph.Walk.nil (augBlockQuotientDigraph D cert hmst) x
  | x, _, .cons he rest =>
      (reverseQuotientWalkToCanonical rest).append
        (.cons ((builtOuterReverseQuotient_adj D cert hmst _ _).mp he) (@Digraph.Walk.nil (augBlockQuotientDigraph D cert hmst) x))

noncomputable def canonicalWalkToReverseQuotient :
    ∀ {x y : Fin (augBlockQuotientDigraph D cert hmst).k},
      (augBlockQuotientDigraph D cert hmst).Walk x y →
      (builtOuterReverseQuotient D cert hmst).Walk y x
  | _, _, .nil x => @Digraph.Walk.nil (builtOuterReverseQuotient D cert hmst) x
  | x, _, .cons he rest =>
      (canonicalWalkToReverseQuotient rest).append
        (.cons ((builtOuterReverseQuotient_adj D cert hmst _ _).mpr he) (@Digraph.Walk.nil (builtOuterReverseQuotient D cert hmst) x))

 theorem reverseQuotientWalkToCanonical_edges {x y : Fin (builtOuterReverseQuotient D cert hmst).k}
    (p : (builtOuterReverseQuotient D cert hmst).Walk x y) :
    (reverseQuotientWalkToCanonical D cert hmst p).edges = p.edges := by
  induction p with
  | nil => rfl
  | @cons x y z he rest ih =>
    exact (digraph_edges_append (reverseQuotientWalkToCanonical D cert hmst rest)
      (@Digraph.Walk.cons (augBlockQuotientDigraph D cert hmst) y x x
        ((builtOuterReverseQuotient_adj D cert hmst x y).mp he)
        (@Digraph.Walk.nil (augBlockQuotientDigraph D cert hmst) x))).trans
      (congrArg (fun n : ℕ => n + 1) ih)

 theorem builtOuterReverseQuotient_isDAG : (builtOuterReverseQuotient D cert hmst).IsDAG := by
  intro v p
  exact (reverseQuotientWalkToCanonical_edges D cert hmst p).symm.trans
    (augmentedBlockQuotient_isDAG D cert hmst v (reverseQuotientWalkToCanonical D cert hmst p))

 theorem builtOuterReverseQuotient_reachable_iff (B C : Fin (augNumBlocks D cert hmst)) :
    (builtOuterReverseQuotient D cert hmst).Reachable B C ↔
      (augBlockQuotientDigraph D cert hmst).Reachable C B := by
  constructor
  · rintro ⟨p⟩; exact ⟨reverseQuotientWalkToCanonical D cert hmst p⟩
  · rintro ⟨p⟩; exact ⟨canonicalWalkToReverseQuotient D cert hmst p⟩

 theorem augNumBlocks_le : augNumBlocks D cert hmst ≤ 6 * G.n := by
  unfold augNumBlocks
  exact (Fintype.card_quotient_le (augBlockSetoid D cert hmst)).trans (card_augState_le D cert hmst)

end SSSP.Outer