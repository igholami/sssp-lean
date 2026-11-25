import SSSP.Outer.OuterGeodesicLift

/-! Ordinary-state geometry of augmented blocks and their internal arcs. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

private theorem augBlock_from_ord {x : RadialParams.StateVertex (outerRadialParams D cert hmst)}
    {y : AugState D cert hmst} (h : AugInSameBlock D cert hmst (.ord x) y) :
    ∃ z, y = .ord z ∧ (outerRadialParams D cert hmst).InSameBlock x z := by
  induction h with
  | refl => exact ⟨x,rfl,Relation.ReflTransGen.refl⟩
  | tail h hstep ih =>
    obtain ⟨z,hz,hblk⟩ := ih
    obtain ⟨ox,oy,e,hox,hoy,ha⟩ := hstep
    rw [hz] at hox
    have hzx : z = ox := AugState.ord.inj hox
    subst ox
    exact ⟨oy,hoy,Relation.ReflTransGen.tail hblk ⟨e,ha⟩⟩

theorem augInSameBlock_ord_ord_iff
    (x y : RadialParams.StateVertex (outerRadialParams D cert hmst)) :
    AugInSameBlock D cert hmst (.ord x) (.ord y) ↔
      (outerRadialParams D cert hmst).InSameBlock x y := by
  constructor
  · intro h
    obtain ⟨z,hz,hblk⟩ := augBlock_from_ord D cert hmst h
    have hyz : y = z := AugState.ord.inj hz
    simpa only [hyz] using hblk
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail h hstep ih =>
      obtain ⟨e,ha⟩ := hstep
      exact Relation.ReflTransGen.tail ih ⟨_,_,e,rfl,rfl,ha⟩

theorem augInSameBlock_ord_iff
    (x : RadialParams.StateVertex (outerRadialParams D cert hmst)) (y : AugState D cert hmst) :
    AugInSameBlock D cert hmst (.ord x) y ↔
      ∃ z, y = .ord z ∧ (outerRadialParams D cert hmst).InSameBlock x z := by
  constructor
  · exact augBlock_from_ord D cert hmst
  · rintro ⟨z,rfl,hz⟩
    exact (augInSameBlock_ord_ord_iff D cert hmst x z).mpr hz

theorem augInternal_macroFree_kind {x y : AugState D cert hmst}
    {k : AugArcKind (outerPrunedGraph D cert hmst).m}
    (ha : AugHasArc D cert hmst x y k) (hnm : k.isMacro = false)
    (hblock : AugInSameBlock D cert hmst x y) :
    ∃ e, k = .ord (.intrastate e) := by
  by_cases hi : k.isIntrastate = true
  · cases k with
    | ord kind =>
      cases kind with
      | intrastate e => exact ⟨e,rfl⟩
      | _ => simp [AugArcKind.isIntrastate, RadialParams.ArcKind.isIntrastate] at hi
    | _ => simp [AugArcKind.isIntrastate] at hi
  · have hni : k.isIntrastate = false := Bool.eq_false_iff.mpr hi
    have hlt := augMacroFree_nonIntrastate_pot_lt D cert hmst ha hnm hni
    have heq := augInSameBlock_preserves_pot D cert hmst hblock
    rw [heq] at hlt
    exact False.elim (RadialParams.lexLt_irrefl _ hlt)

theorem augInternal_macroFree_geometry {x y : AugState D cert hmst}
    {k : AugArcKind (outerPrunedGraph D cert hmst).m}
    (ha : AugHasArc D cert hmst x y k) (hnm : k.isMacro = false)
    (hblock : AugInSameBlock D cert hmst x y) :
    ∃ (ox oy : RadialParams.StateVertex (outerRadialParams D cert hmst))
      (e : Fin (outerPrunedGraph D cert hmst).m),
      x = .ord ox ∧ y = .ord oy ∧ k = .ord (.intrastate e) ∧
      (outerRadialParams D cert hmst).HasArc ox oy (.intrastate e) := by
  obtain ⟨e,hk⟩ := augInternal_macroFree_kind D cert hmst ha hnm hblock
  subst k
  obtain ⟨ox,oy,hx,hy,h⟩ := ha
  exact ⟨ox,oy,e,hx,hy,rfl,h⟩

noncomputable def blockOriginalEdge {H : PosGraph} (P : RadialParams H)
    (B : Fin P.numBlocks) (f : Fin (blockMultigraph P B).m) : Fin H.m :=
  ((blockEdgeList P B)[f.val]'f.isLt).2.2

theorem blockOriginalEdge_weight {H : PosGraph} (P : RadialParams H)
    (B : Fin P.numBlocks) (f : Fin (blockMultigraph P B).m) :
    (blockMultigraph P B).w f = H.w (blockOriginalEdge P B f) := rfl

theorem blockEdgeStep_hasArc {H : PosGraph} (P : RadialParams H)
    (B : Fin P.numBlocks) (i j : Fin (blockSize P B))
    (f : Fin (blockMultigraph P B).m)
    (hs : (blockMultigraph P B).EdgeStep i j f) :
    P.HasArc (blockStateEquiv P B i).1 (blockStateEquiv P B j).1
      (.intrastate (blockOriginalEdge P B f)) := by
  let t := (blockEdgeList P B)[f.val]'f.isLt
  have hm : t ∈ blockEdgeList P B := List.getElem_mem f.isLt
  have ha := (mem_blockEdgeList P B t.1 t.2.1 t.2.2).mp hm
  change (t.1 = i ∧ t.2.1 = j) ∨ (t.1 = j ∧ t.2.1 = i) at hs
  change P.HasArc (blockStateEquiv P B i).1 (blockStateEquiv P B j).1
    (.intrastate t.2.2)
  rcases hs with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · simpa only [hi,hj] using ha
  · simpa only [hi,hj] using P.hasArc_intrastate_symm ha

theorem blockHasArc_edgeStep {H : PosGraph} (P : RadialParams H)
    (B : Fin P.numBlocks) (i j : Fin (blockSize P B)) (e : Fin H.m)
    (ha : P.HasArc (blockStateEquiv P B i).1 (blockStateEquiv P B j).1 (.intrastate e)) :
    ∃ f : Fin (blockMultigraph P B).m,
      (blockMultigraph P B).EdgeStep i j f ∧
      (blockMultigraph P B).w f = H.w e := by
  have hm := (mem_blockEdgeList P B i j e).mpr ha
  obtain ⟨idx,hidx,heq⟩ := List.getElem_of_mem hm
  refine ⟨⟨idx,hidx⟩,?_,?_⟩
  · left
    change (blockEdgeList P B)[idx].1 = i ∧ (blockEdgeList P B)[idx].2.1 = j
    rw [heq]
    exact ⟨rfl,rfl⟩
  · change H.w (blockEdgeList P B)[idx].2.2 = H.w e
    rw [heq]

end SSSP.Outer
