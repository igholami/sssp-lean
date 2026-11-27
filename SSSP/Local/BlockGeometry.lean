import SSSP.Local.ThresholdComponents

/-! Generic edge identifiers and intrastate geometry of radial blocks. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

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
