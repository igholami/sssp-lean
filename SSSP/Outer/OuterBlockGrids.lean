import SSSP.Outer.OuterGridConstruction
import SSSP.Local.StoredSeparateGrid

/-! Separate block grids consume the retained cutoff and optional name. Actual
upper thresholds are stored doubled, avoiding real division by two. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

noncomputable def outerSeparateSteps (D : OwnerDecomp G T b) : ℕ :=
  Nat.clog 2 (8 * 16 ^ 2 * D.h + 1)

theorem outerStoredCutoff_pos (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) : 0 < p.inputs.cutoff B :=
  (mkOuterGridCtxOf D cert hmst p.inputs).blkCutoff_pos B hns

theorem outerBlockWeight_lt_separateTop (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m) :
    (blockMultigraph (outerRadialParams D cert hmst) B).w e <
      (2:ℝ)^(outerSeparateSteps D)*p.inputs.cutoff B :=
  (mkOuterGridCtxOf D cert hmst p.inputs).localSteps_cov B hns e

attribute [local irreducible] outerSeparateSteps

abbrev SeparateOuterBlockGrid (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks) :=
  StoredSeparateGrid (outerSeparateSteps D) (p.inputs.cutoff B) ((p.entry B).map Prod.snd)

namespace SeparateOuterBlockGrid
variable {p : OuterGridPreparation D cert hmst}
  {B : Fin (outerRadialParams D cert hmst).numBlocks}
theorem coverage (out : SeparateOuterBlockGrid p B)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B)
    (e : Fin (blockMultigraph (outerRadialParams D cert hmst) B).m)
    (he : p.inputs.cutoff B ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e) :
    ∃ i : Fin out.grid.len, out.grid.base i ≤ (blockMultigraph (outerRadialParams D cert hmst) B).w e ∧
      (blockMultigraph (outerRadialParams D cert hmst) B).w e < 2*out.grid.base i :=
  out.covers _ he (outerBlockWeight_lt_separateTop p B hns e).le
end SeparateOuterBlockGrid

noncomputable def buildSeparateOuterBlockGrid (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) : Comp (SeparateOuterBlockGrid p B) :=
  let cutoff := Comp.emit .arrayRead (p.inputs.cutoff B)
  let entry := Comp.emitN .arrayRead 3 (p.entry B)
  let stored := buildStoredSeparateGrid (outerSeparateSteps D) cutoff.val
    (outerStoredCutoff_pos p B hns) (entry.val.map Prod.snd)
  { val := stored.val, trace := cutoff.trace ++ entry.trace ++ stored.trace }

theorem buildSeparateOuterBlockGrid_cost (p : OuterGridPreparation D cert hmst)
    (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (hns : 2 ≤ blockSize (outerRadialParams D cert hmst) B) :
    (buildSeparateOuterBlockGrid p B hns).cost ≤ 100+64*(outerSeparateSteps D) := by
  have hs := buildStoredSeparateGrid_cost (outerSeparateSteps D) (p.inputs.cutoff B)
    (outerStoredCutoff_pos p B hns) ((p.entry B).map Prod.snd)
  unfold buildSeparateOuterBlockGrid
  simp only [Comp.cost, List.length_append, Comp.emit, Comp.emitN,
    List.length_replicate, List.length_cons, List.length_nil]
  change 1+3+(buildStoredSeparateGrid (outerSeparateSteps D) (p.inputs.cutoff B)
    (outerStoredCutoff_pos p B hns) ((p.entry B).map Prod.snd)).cost ≤ _
  omega

end SSSP.Outer
