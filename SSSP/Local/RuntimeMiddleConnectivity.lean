import SSSP.Local.RuntimeMiddleForestSemantics
import SSSP.Local.RuntimeMiddleGridPresence
import SSSP.Local.RuntimeGlobalTerminalMap

/-! Actual middle components coincide with the computed global-terminal map.
All selected tree edges are either already contracted below the cutoff or
present in the executed significant-event stream. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}

 theorem runtimeSelectedBlock_nontrivial (B : Fin computed.prepared.partition.size)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected) :
    2≤(computed.trees B).block.graph.n := by
  have hm : e∈(computed.trees B).block.tree.edges := by
    rw [←(computed.trees B).selected_spec]
    exact List.mem_toFinset.mpr he
  have hc : 0<(computed.trees B).block.tree.edges.card := Finset.card_pos.mpr ⟨e,hm⟩
  have hn : 1≤(computed.trees B).block.graph.n := by have h:=(computed.trees B).block.root.isLt;omega
  have ht := (computed.trees B).block.tree.card_edges hn
  omega

 theorem runtimeMiddleEvent_preserves_global (event : RuntimeMiddleJoinEvent p prelude) :
    runtimeGlobalTerminalSpec p prelude representative event.original.2.source=
      runtimeGlobalTerminalSpec p prelude representative event.original.2.target := by
  have hs := runtimeGlobalTerminalSpec_unaligned p prelude representative event.original.1 event.unaligned
    event.original.2.source (RuntimeMiddleJoinEvent.source_block p prelude event)
  have ht := runtimeGlobalTerminalSpec_unaligned p prelude representative event.original.1 event.unaligned
    event.original.2.target (RuntimeMiddleJoinEvent.target_block p prelude event)
  exact hs.trans ht.symm

namespace RuntimeMiddleJoinStream
variable (stream : RuntimeMiddleJoinStream p prelude hlarge)

def unionOps : List (UFOp computed.prepared.packing.arrays.inverse.size) :=
  stream.events.map (fun event =>.union event.original.2.source event.original.2.target)

 theorem connected_global {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (h : ufEquiv stream.unionOps u v) :
    runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v := by
  induction h with
  | rel a b hab =>
    obtain ⟨event,_,he⟩ := List.mem_map.mp hab
    have he' : event.original.2.source=a ∧event.original.2.target=b := by simpa only [UFOp.union.injEq] using he
    have hh := runtimeMiddleEvent_preserves_global (representative:=representative) event
    rw [he'.1,he'.2] at hh
    exact hh
  | refl a =>rfl
  | symm a b hab ih =>exact ih.symm
  | trans a b c hab hbc ih₁ ih₂ =>exact ih₁.trans ih₂

 theorem contains_selected (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected)
    (habove : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e) :
    ∃event∈stream.events,
      event.original.2.source=representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e)) ∧
      event.original.2.target=representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)) := by
  have hns := runtimeSelectedBlock_nontrivial B e he
  obtain ⟨grid,hgrid⟩ := Option.isSome_iff_exists.mp (presence B hns unaligned)
  let sources := readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h =>h)
  have hm : e∈sources.val.map RuntimeMiddleJoinSource.edge := by
    rw [readRuntimeMiddleJoinSources_edgeIDs]
    exact List.mem_filter.mpr ⟨he,decide_eq_true habove⟩
  obtain ⟨source,hs,hsource⟩ := List.mem_map.mp hm
  have horiginal : (⟨B,source⟩ : (B : Fin computed.prepared.partition.size)×RuntimeMiddleJoinSource p prelude B)∈
      (buildRuntimeMiddleBlockEvents p prelude hlarge B).val.map RuntimeMiddleJoinEvent.original := by
    rw [buildRuntimeMiddleBlockEvents_originals prelude hlarge B unaligned grid hgrid]
    exact List.mem_map.mpr ⟨source,hs,rfl⟩
  obtain ⟨event,hev,horiginal⟩ := List.mem_map.mp horiginal
  refine ⟨event,?_,?_,?_⟩
  · rw [stream.events_eq]
    apply List.mem_flatMap.mpr
    refine ⟨B,List.mem_finRange _,?_⟩
    rw [stream.cache_eq]
    exact hev
  · rw [horiginal,source.source_eq,hsource,representative.property]
  · rw [horiginal,source.target_eq,hsource,representative.property]

 theorem selected_connected (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (e : Fin (computed.trees B).block.graph.m) (he : e∈(computed.trees B).selected) :
    ufEquiv stream.unionOps
      (representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e)))
      (representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.v e))) := by
  by_cases habove : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e
  · obtain ⟨event,hev,hs,ht⟩ := stream.contains_selected (representative:=representative) presence B unaligned e he habove
    apply Relation.EqvGen.rel
    exact List.mem_map.mpr ⟨event,hev,by rw [hs,ht]⟩
  · have hret : e∈(prelude.components B).retained := by
      rw [(prelude.components B).retained_eq]
      exact List.mem_filter.mpr ⟨he,decide_eq_true (lt_of_not_ge habove)⟩
    have heq : (prelude.components B).components.representative ((computed.trees B).block.graph.u e)=
        (prelude.components B).components.representative ((computed.trees B).block.graph.v e) :=
      ((prelude.components B).components.same_iff _ _).mpr
        (reachableIn_of_edge (List.mem_toFinset.mpr hret) (Or.inl ⟨rfl,rfl⟩))
    have hh : representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.u e))=
        representative.val ((computed.trees B).block.embed ((computed.trees B).block.graph.v e)) := by
      rw [representative.property,representative.property,heq]
    rw [hh]
    exact Relation.EqvGen.refl _

 theorem block_connected (presence : RuntimeMiddleGridPresence prelude)
    (B : Fin computed.prepared.partition.size) (unaligned : (prelude.cutoffs.2 B).classID=none)
    (u v : Fin (computed.trees B).block.graph.n) :
    ufEquiv stream.unionOps (representative.val ((computed.trees B).block.embed u))
      (representative.val ((computed.trees B).block.embed v)) := by
  obtain ⟨walk,hw⟩ := (computed.trees B).block.tree.connected u v
  induction walk with
  | nil x =>exact .refl _
  | @cons x y z e hxy rest ih =>
    have he : e∈(computed.trees B).selected := by
      apply List.mem_toFinset.mp
      rw [(computed.trees B).selected_spec]
      exact hw.1
    have hstep := stream.selected_connected (representative:=representative) presence B unaligned e he
    rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [hx,hy] at hstep
      exact .trans _ _ _ hstep (ih hw.2)
    · rw [hx,hy] at hstep
      exact .trans _ _ _ (.symm _ _ hstep) (ih hw.2)

 theorem global_connected (presence : RuntimeMiddleGridPresence prelude)
    (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (he : runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v) :
    ufEquiv stream.unionOps (representative.val u) (representative.val v) := by
  have hb : computed.prepared.partition.stateBlock u=computed.prepared.partition.stateBlock v :=
    (runtimeGlobalTerminalSpec_block p prelude representative u).symm.trans
      ((congrArg computed.prepared.partition.stateBlock he).trans
        (runtimeGlobalTerminalSpec_block p prelude representative v))
  let B := computed.prepared.partition.stateBlock u
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff u).mp rfl
  obtain ⟨j,hj⟩ := ((computed.trees B).block.range_iff v).mp hb.symm
  cases hc : (prelude.cutoffs.2 B).classID with
  | none =>
    have hh := stream.block_connected (representative:=representative) presence B hc i j
    simpa only [hi,hj] using hh
  | some classID =>
    have hu := runtimeGlobalTerminalSpec_aligned p prelude representative B classID hc u rfl
    have hv := runtimeGlobalTerminalSpec_aligned p prelude representative B classID hc v hb.symm
    have hr := hu.symm.trans (he.trans hv)
    rw [hr]
    exact Relation.EqvGen.refl _

 theorem connected_iff_global (presence : RuntimeMiddleGridPresence prelude)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    ufEquiv stream.unionOps (representative.val u) (representative.val v) ↔
      runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v := by
  constructor
  · intro h
    have hh := stream.connected_global (representative:=representative) h
    simpa only [runtimeGlobalTerminalSpec_tiny_idempotent p prelude representative] using hh
  · exact stream.global_connected presence u v

end RuntimeMiddleJoinStream

namespace RuntimeMiddleJoinForest
variable (out : RuntimeMiddleJoinForest p prelude hlarge representative)

 theorem recordOps_perm :
    (out.records.map (fun record =>UFOp.union record.1 record.2.1)).Perm out.source.unionOps := by
  rw [out.records_eq,List.map_map]
  simpa only [RuntimeMiddleJoinEvent.rounded,Function.comp_def,RuntimeMiddleJoinStream.unionOps] using
    out.ordered_perm.map (fun event =>UFOp.union event.original.2.source event.original.2.target)

 theorem sameComponent_raw (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.result.forest.sameComponent (out.result.terminalLeaf u) (out.result.terminalLeaf v) ↔
      out.raw.forest.sameComponent (enumeratedKruskalLeaf out.records (representative.val u))
        (enumeratedKruskalLeaf out.records (representative.val v)) := by
  have hsame : out.result.forest.sameComponent (out.result.terminalLeaf u) (out.result.terminalLeaf v) ↔
      out.raw.forest.sameComponent (out.terminal u) (out.terminal v) := by
    rw [←out.flattened.sameComponent]
    have h := out.result.lca_raw u v
    rw [←not_iff_not]
    rw [←out.result.forest.lca_eq_none_iff,←out.flattened.rewired.forest.lca_eq_none_iff]
    rw [←h,Option.map_eq_none_iff]
  exact hsame.trans (by rw [out.terminal_eq,out.terminal_eq])

 theorem root_iff (presence : RuntimeMiddleGridPresence prelude)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.result.forest.rootOf (out.result.terminalLeaf u)=out.result.forest.rootOf (out.result.terminalLeaf v) ↔
      runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v := by
  have hrel : (fun a b =>UFOp.union a b∈out.records.map (fun record =>UFOp.union record.1 record.2.1))=
      (fun a b =>UFOp.union a b∈out.source.unionOps) := by
    funext a b
    exact propext out.recordOps_perm.mem_iff
  change out.result.forest.sameComponent (out.result.terminalLeaf u) (out.result.terminalLeaf v) ↔_
  rw [out.sameComponent_raw,out.raw.connected]
  change Relation.EqvGen _ _ _ ↔_
  rw [hrel]
  exact out.source.connected_iff_global presence u v

end RuntimeMiddleJoinForest
end SSSP.Local
