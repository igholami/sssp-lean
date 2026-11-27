import SSSP.Local.RuntimePrunedChildSCC
import SSSP.Local.HierarchyRankWitnesses
import SSSP.Primitives.GroupedSCCPartitionDAG

/-! Acyclicity of the actual provenance graph of the returned dense hierarchy.
Every edge consumes its original state arc; SCC partition facts are proofs only. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
namespace RuntimePrunedLocalForest
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {pivots : List (Fin G.n)} {hn : pivots.Nodup} {hp : ∀v,v∈pivots ↔ v∈D.A}
  (output : RuntimePrunedLocalForest G T D pivots hn hp)

 theorem rankGraph_isDAG {states arcs : ℕ}
    (stateMap : Fin states≃Fin output.source.source.source.source.computed.prepared.packing.arrays.inverse.size)
    (queries : TreeQueryIndex output.result.forest)
    (src dst : Fin arcs → Fin states) (weight : Fin arcs → ℝ)
    (harc : ∀e,∃kind,(localRadialParams G T D).HasArc
      (output.source.source.source.source.computed.prepared.packing.index.symm (stateMap (src e)))
      (output.source.source.source.source.computed.prepared.packing.index.symm (stateMap (dst e))) kind ∧
        weight e=(localRadialParams G T D).arcLen kind) :
    (buildHierarchyRankGraph output.result.forest queries output.result.height
      (fun s=>output.result.terminalLeaf (stateMap s)) src dst weight).val.IsDAG := by
  let F := output.result.forest
  let leaf := fun s=>output.result.terminalLeaf (stateMap s)
  let index := output.source.source.source.source.computed.prepared.packing.index
  let reach : Option (Fin output.result.size)  →  Fin states  →  Fin states  →  Prop := fun group s t=>
    match group with
    | none=>DirThresholdReach G T D (fun _=>True) (index.symm (stateMap s)) (index.symm (stateMap t))
    | some C=>DirThresholdReach G T D (fun w=>w<output.result.height C) (index.symm (stateMap s)) (index.symm (stateMap t))
  have htrans : ∀g s t u,reach g s t → reach g t u → reach g s u := by
    intro g s t u hs ht
    cases g <;> exact dirThresholdReach_trans G T D hs ht
  have hinside : ∀u s t,F.IsAncestor u (leaf s) → F.IsAncestor u (leaf t) → reach (F.parent u) s t := by
    intro u s t hs ht
    cases hparent : F.parent u with
    | none=>
      have hsame : F.sameComponent (leaf s) (leaf t) :=
        (F.rootOf_eq_of_isAncestor hs).trans (F.rootOf_eq_of_isAncestor ht).symm
      have hSCC := (output.terminal_global_scc (stateMap s) (stateMap t)).mp hsame
      simpa only [hparent,reach] using hSCC.1
    | some C=>
      have hSCC := output.same_child_scc u C hparent (stateMap s) (stateMap t) hs ht
      simpa only [hparent,reach] using hSCC.1
  have hseparate : ∀u v,u≠v → F.parent u=F.parent v → ∀s t,
      F.IsAncestor u (leaf s) → F.IsAncestor v (leaf t) → ¬(reach (F.parent u) s t ∧ reach (F.parent u) t s) := by
    intro u v hne hgroup s t hs ht hboth
    cases hparent : F.parent u with
    | none=>
      have hvparent : F.parent v=none := hgroup.symm.trans hparent
      have hSCC : DirThresholdSCC G T D (fun _=>True) (index.symm (stateMap s)) (index.symm (stateMap t)) := by
        simpa only [hparent,reach,DirThresholdSCC] using hboth
      have hsame := (output.terminal_global_scc (stateMap s) (stateMap t)).mpr hSCC
      have hru : F.rootOf u=u := by
        have hd := F.depth_root u hparent
        change F.ancestorAt u 0=u
        simpa only [hd] using F.ancestorAt_depth u
      have hrv : F.rootOf v=v := by
        have hd := F.depth_root v hvparent
        change F.ancestorAt v 0=v
        simpa only [hd] using F.ancestorAt_depth v
      have hu : F.rootOf (leaf s)=u := (F.rootOf_eq_of_isAncestor hs).trans hru
      have hv : F.rootOf (leaf t)=v := (F.rootOf_eq_of_isAncestor ht).trans hrv
      exact hne (hu.symm.trans (hsame.trans hv))
    | some C=>
      have hvparent : F.parent v=some C := hgroup.symm.trans hparent
      apply output.distinct_children_not_scc C u v hparent hvparent hne (stateMap s) (stateMap t) hs ht
      simpa only [hparent,reach,DirThresholdSCC] using hboth
  apply Digraph.isDAG_of_grouped_scc_partition _ F.parent reach htrans (fun u s=>F.IsAncestor u (leaf s)) hinside hseparate
  intro u v he
  obtain ⟨e,record,hrecord,hsource,htarget⟩ :=
    (buildHierarchyRankGraph_adj F queries output.result.height leaf src dst weight u v).mp he
  obtain ⟨hpu,hpv,hs,ht,hne,horigin,hweight⟩ :=
    hierarchyRankProjectionSpec_witness F output.result.height leaf src dst weight e record hrecord
  rw [hsource] at hpu hs hne
  rw [htarget] at hpv ht hne
  refine ⟨hne,hpu.trans hpv.symm,src e,dst e,hs,ht,?_⟩
  obtain ⟨kind,hArc,hLength⟩ := harc e
  let walk : (localRadialParams G T D).StateWalk (index.symm (stateMap (src e))) (index.symm (stateMap (dst e))) :=
    .cons kind hArc (.nil _)
  cases hparent : F.parent u with
  | none=>exact ⟨walk,True.intro⟩
  | some C=>
    have hlight := hweight C (hpu.symm.trans hparent)
    refine ⟨walk,?_⟩
    have hnonneg : 0≤weight e := by rw [hLength];exact (localRadialParams G T D).arcLen_nonneg kind
    simpa only [walk,RadialParams.StateWalk.maxArcLen,←hLength,max_eq_left hnonneg] using hlight
end RuntimePrunedLocalForest
end SSSP.Local
