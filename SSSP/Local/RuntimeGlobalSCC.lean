import SSSP.Local.RuntimeStrictThresholds

/-! Roots of the actual class-flattened forest are exact global SCCs. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
namespace RuntimeLocalGridAssembly
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimeLocalGridAssembly G T D pivots hn hp)

 theorem terminal_global_scc
    (s t : Fin output.source.computed.prepared.packing.arrays.inverse.size) :
    output.gridded.source.forest.sameComponent (output.terminal s) (output.terminal t) ↔
      DirThresholdSCC G T D (fun _=>True)
        (output.source.computed.prepared.packing.index.symm s) (output.source.computed.prepared.packing.index.symm t) := by
  constructor
  · intro hsame
    cases hlca : output.gridded.source.forest.lca (output.terminal s) (output.terminal t) with
    | none=>exact False.elim ((output.gridded.source.forest.lca_eq_none_iff _ _).mp hlca hsame)
    | some C=>
      have hC := output.heights_nonnegative C
      have hbound : forestBottleneckValue output.gridded.source.forest output.gridded.source.merges.height
          output.terminal s t≤(output.gridded.source.merges.height C:WithTop ℝ) := by
        simp only [forestBottleneckValue,hlca,le_refl]
      obtain ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩ := (output.terminal_scc _ hC s t).mp hbound
      exact ⟨⟨forward,True.intro⟩,⟨backward,True.intro⟩⟩
  · rintro ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩
    let V := max forward.maxArcLen backward.maxArcLen
    have hV : 0≤V := forward.maxArcLen_nonneg.trans (le_max_left _ _)
    have hSCC : DirThresholdSCC G T D (fun w=>w≤V)
        (output.source.computed.prepared.packing.index.symm s) (output.source.computed.prepared.packing.index.symm t) :=
      ⟨⟨forward,le_max_left _ _⟩,⟨backward,le_max_right _ _⟩⟩
    have hbound := (output.terminal_scc V hV s t).mpr hSCC
    by_contra hnot
    have hnone := (output.gridded.source.forest.lca_eq_none_iff _ _).mpr hnot
    have htop : (⊤:WithTop ℝ)≤(V:WithTop ℝ) := by
      simpa only [forestBottleneckValue,hnone] using hbound
    simp at htop
end RuntimeLocalGridAssembly

namespace RuntimeClassFlattening
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimeClassFlattening G T D pivots hn hp)

 theorem terminal_global_scc
    (s t : Fin output.source.source.computed.prepared.packing.arrays.inverse.size) :
    output.flattened.rewired.forest.sameComponent (output.source.terminal s) (output.source.terminal t) ↔
      DirThresholdSCC G T D (fun _=>True)
        (output.source.source.computed.prepared.packing.index.symm s) (output.source.source.computed.prepared.packing.index.symm t) :=
  (output.flattened.sameComponent s t).trans (output.source.terminal_global_scc s t)
end RuntimeClassFlattening
end SSSP.Local
