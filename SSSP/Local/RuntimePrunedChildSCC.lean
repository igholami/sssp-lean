import SSSP.Local.RuntimePrunedHeights
import SSSP.Local.RuntimeGlobalSCC
import SSSP.Local.RuntimeChildSCC

/-! Exact strict-threshold children and global SCC roots after dense pruning. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
namespace RuntimePrunedLocalForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimePrunedLocalForest G T D pivots hn hp)

 theorem same_child_scc (c C : Fin output.result.size) (hc : output.result.forest.parent c=some C)
    (s t : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (hs : output.result.forest.IsAncestor c (output.result.terminalLeaf s))
    (ht : output.result.forest.IsAncestor c (output.result.terminalLeaf t)) :
    DirThresholdSCC G T D (fun w=>w<output.result.height C)
      (output.source.source.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.source.source.computed.prepared.packing.index.symm t) := by
  cases hlca : output.result.forest.lca (output.result.terminalLeaf s) (output.result.terminalLeaf t) with
  | none=>
    exact False.elim ((output.result.forest.lca_eq_none_iff _ _).mp hlca
      ((output.result.forest.sameComponent_iff_exists_common _ _).mpr ⟨c,hs,ht⟩))
  | some L=>
    have hL := output.result.forest.lca_isAncestor_of_common hlca hs ht
    have hheight := forestHeight_ancestor output.result.forest output.result.height output.height_parent c L hL
    have hgap := output.height_parent_gap c C hc
    have hpositive := output.parent_positive c C hc
    have hflat : output.source.source.flattened.rewired.forest.lca
        (output.source.source.source.terminal s) (output.source.source.source.terminal t)=some (output.result.embed L) := by
      simpa only [hlca,Option.map_some] using (output.result.lca_raw s t).symm
    have hrounded : 2*roundedForestHeight output.source.source.source.gridded
        output.source.source.source.heights_nonnegative (output.result.embed L)≤output.result.height C := by
      have hround : output.result.height L=roundedForestHeight output.source.source.source.gridded
          output.source.source.source.heights_nonnegative (output.result.embed L) :=
        (output.result.height_eq L).trans (output.source.height_eq _)
      rw [←hround]
      linarith
    apply (output.source.source.source.terminal_strict_scc _ s t).mp
    exact flattened_lca_raw_upper_strict _ _ _ output.source.source.flattened s t _ hflat _ hpositive hrounded

 theorem distinct_children_not_scc (C c1 c2 : Fin output.result.size)
    (hp1 : output.result.forest.parent c1=some C) (hp2 : output.result.forest.parent c2=some C) (hne : c1≠c2)
    (s t : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (hs : output.result.forest.IsAncestor c1 (output.result.terminalLeaf s))
    (ht : output.result.forest.IsAncestor c2 (output.result.terminalLeaf t)) :
    ¬DirThresholdSCC G T D (fun w=>w<output.result.height C)
      (output.source.source.source.source.computed.prepared.packing.index.symm s)
      (output.source.source.source.source.computed.prepared.packing.index.symm t) := by
  intro hSCC
  have hlca := lca_of_distinct_children output.result.forest C c1 c2 _ _ hp1 hp2 hne hs ht
  have hflat : output.source.source.flattened.rewired.forest.lca
      (output.source.source.source.terminal s) (output.source.source.source.terminal t)=some (output.result.embed C) := by
    simpa only [hlca,Option.map_some] using (output.result.lca_raw s t).symm
  have hlo := flattened_lca_raw_lower _ output.source.source.source.heights_nonnegative _
    output.source.source.flattened s t _ hflat
  have hround : output.result.height C=roundedForestHeight output.source.source.source.gridded
      output.source.source.source.heights_nonnegative (output.result.embed C) :=
    (output.result.height_eq C).trans (output.source.height_eq _)
  have hlt := (output.source.source.source.terminal_strict_scc _ s t).mpr hSCC
  rw [←hround] at hlo
  exact not_lt_of_ge hlo hlt

 theorem terminal_global_scc (s t : Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size) :
    output.result.forest.sameComponent (output.result.terminalLeaf s) (output.result.terminalLeaf t) ↔
      DirThresholdSCC G T D (fun _=>True)
        (output.source.source.source.source.computed.prepared.packing.index.symm s)
        (output.source.source.source.source.computed.prepared.packing.index.symm t) := by
  rw [←output.source.source.terminal_global_scc]
  have he := output.result.lca_raw s t
  constructor
  · intro hsame
    by_contra hnot
    have hnone := (output.source.source.flattened.rewired.forest.lca_eq_none_iff _ _).mpr hnot
    rw [hnone] at he
    cases hlca : output.result.forest.lca (output.result.terminalLeaf s) (output.result.terminalLeaf t) with
    | none=>exact (output.result.forest.lca_eq_none_iff _ _).mp hlca hsame
    | some C=>simp only [hlca,Option.map_some] at he;cases he
  · intro hsame
    by_contra hnot
    have hnone := (output.result.forest.lca_eq_none_iff _ _).mpr hnot
    rw [hnone,Option.map_none] at he
    exact (output.source.source.flattened.rewired.forest.lca_eq_none_iff _ _).mp he.symm hsame
end RuntimePrunedLocalForest
end SSSP.Local
