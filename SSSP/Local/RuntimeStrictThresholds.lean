import SSSP.Local.RuntimeRoundedForest

/-! Strict threshold connectivity of the actual raw reconstruction. The finite
walk witnesses convert a strict bound to a smaller non-strict bound. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

 theorem dirThresholdSCC_lt_iff_exists (W : ℝ)
    (x y : RadialParams.StateVertex (localRadialParams G T D)) :
    DirThresholdSCC G T D (fun w=>w<W) x y ↔
      ∃V : ℝ,0≤V ∧ V<W ∧ DirThresholdSCC G T D (fun w=>w≤V) x y := by
  constructor
  · rintro ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩
    exact ⟨max forward.maxArcLen backward.maxArcLen,
      forward.maxArcLen_nonneg.trans (le_max_left _ _),max_lt hf hb,
      ⟨⟨forward,le_max_left _ _⟩,⟨backward,le_max_right _ _⟩⟩⟩
  · rintro ⟨V,hV,hVW,⟨⟨forward,hf⟩,⟨backward,hb⟩⟩⟩
    exact ⟨⟨forward,lt_of_le_of_lt hf hVW⟩,⟨backward,lt_of_le_of_lt hb hVW⟩⟩

namespace RuntimeLocalGridAssembly
variable {G T D} {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimeLocalGridAssembly G T D pivots hn hp)

 theorem terminal_strict_scc (W : ℝ)
    (s t : Fin output.source.computed.prepared.packing.arrays.inverse.size) :
    forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height output.terminal s t<(W:WithTop ℝ) ↔
      DirThresholdSCC G T D (fun w=>w<W)
        (output.source.computed.prepared.packing.index.symm s) (output.source.computed.prepared.packing.index.symm t) := by
  rw [dirThresholdSCC_lt_iff_exists]
  constructor
  · intro h
    cases hlca : output.gridded.source.forest.lca (output.terminal s) (output.terminal t) with
    | none=>
      have hh : (⊤:WithTop ℝ)<(W:WithTop ℝ) := by
        simpa only [forestBottleneckValue,hlca] using h
      exact False.elim (not_lt_of_ge le_top hh)
    | some C=>
      have hCW : output.gridded.source.merges.height C<W := by
        simpa only [forestBottleneckValue,hlca,WithTop.coe_lt_coe] using h
      have hC := output.heights_nonnegative C
      refine ⟨output.gridded.source.merges.height C,hC,hCW,(output.terminal_scc _ hC s t).mp ?_⟩
      simp only [forestBottleneckValue,hlca,le_refl]
  · rintro ⟨V,hV,hVW,hSCC⟩
    exact lt_of_le_of_lt ((output.terminal_scc V hV s t).mpr hSCC) (WithTop.coe_lt_coe.mpr hVW)
end RuntimeLocalGridAssembly
end SSSP.Local
