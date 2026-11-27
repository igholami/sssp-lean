import SSSP.Outer.StoredActualBlockConnectivity
import SSSP.Outer.EmbeddedBlockTree
import SSSP.Outer.StoredRootedWeightedTree
import SSSP.Primitives.MSTSelection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  {state : StoredAugmentedStateGraph data} {blocks : StoredAugmentedBlockPartition data}
  (source : StoredActualBlockInput state blocks)
namespace StoredActualBlockInput
variable {B : Fin blocks.size} (out : source.input.StoredPartGraph B)

theorem internal_symm {x y : Fin data.size} {w : ℝ}
    (same : blocks.stateBlock x=blocks.stateBlock y)
    (arc : (y,w)∈(storedMacroFreeWeightedGraph state.network).adj x) :
    (x,w)∈(storedMacroFreeWeightedGraph state.network).adj y := by
  have arc' : (data.index (data.index.symm y),w)∈
      (storedMacroFreeWeightedGraph state.network).adj (data.index (data.index.symm x)) := by simpa using arc
  obtain ⟨kind,ha,hfree,hw⟩ := (storedMacroFreeWeightedGraph_mem_augmented state.network _ _ _).mp arc'
  have hsame : AugInSameBlock D cert hmst (data.index.symm x) (data.index.symm y) := by
    apply (blocks.same_iff _ _).mp
    simpa only [Equiv.apply_symm_apply] using same
  obtain ⟨ox,oy,i,hx,hy,hk,hi⟩ := augInternal_macroFree_geometry D cert hmst ha hfree hsame
  have rev : AugHasArc D cert hmst (data.index.symm y) (data.index.symm x) (.ord (.intrastate i)) :=
    ⟨oy,ox,hy,hx,(outerRadialParams D cert hmst).hasArc_intrastate_symm hi⟩
  have hh := (storedMacroFreeWeightedGraph_mem_augmented state.network
    (data.index.symm y) (data.index.symm x) w).mpr ⟨.ord (.intrastate i),rev,rfl,by simpa only [hk] using hw⟩
  simpa only [Equiv.apply_symm_apply] using hh

theorem local_arc {i j : Fin out.graph.n} (e : Fin out.graph.m) (step : out.graph.EdgeStep i j e) :
    (out.state j,out.graph.w e)∈(storedMacroFreeWeightedGraph state.network).adj (out.state i) := by
  have he := out.arc_mem e
  have hm := source.nonmacro B (out.arc e) he
  have direct : (out.state (out.graph.v e),out.graph.w e)∈
      (storedMacroFreeWeightedGraph state.network).adj (out.state (out.graph.u e)) := by
    rw [out.state_source,out.state_target,out.weight_eq]
    exact (buildStoredMacroFreeWeightedGraph_mem state.network _ _ _).mpr ⟨out.arc e,rfl,rfl,hm,rfl⟩
  rcases step with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · simpa only [hu,hv] using direct
  · have same : blocks.stateBlock (out.state (out.graph.u e))=blocks.stateBlock (out.state (out.graph.v e)) := by
      rw [←source.part_eq,out.state_part,out.state_part]
    simpa only [hu,hv] using internal_symm same direct

theorem internal_arc {u v : Fin data.size} {w : ℝ}
    (hu : blocks.stateBlock u=B) (hv : blocks.stateBlock v=B)
    (arc : (v,w)∈(storedMacroFreeWeightedGraph state.network).adj u) (hne : u≠v) :
    ∃i j e,out.state i=u ∧ out.state j=v ∧ out.graph.EdgeStep i j e ∧ out.graph.w e=w := by
  obtain ⟨e,hs,ht,hm,hw⟩ := (buildStoredMacroFreeWeightedGraph_mem state.network _ _ _).mp arc
  change state.graph.src e=u at hs
  change state.graph.dst e=v at ht
  have he := source.complete B e hm (by rw [hs];exact hu) (by rw [ht];exact hv) (by simpa only [hs,ht] using hne)
  have hpu : source.input.part u=B := source.part_eq ▸ hu
  have hpv : source.input.part v=B := source.part_eq ▸ hv
  obtain ⟨j,hstep,hweight⟩ := out.arc_step e he hs ht hpu hpv
  exact ⟨_,_,j,out.state_stateEquiv _,out.state_stateEquiv _,hstep,hweight.trans hw⟩

noncomputable def embedded (tree : SpanningTree out.graph) (isMST : tree.IsMST)
    (root : Fin out.graph.n) (rooted : RootedWeightedTree tree root) :
    EmbeddedBlockTree (storedMacroFreeWeightedGraph state.network) (fun v => blocks.stateBlock v=B) where
  graph := out.graph
  tree := tree
  isMST := isMST
  root := root
  rooted := rooted
  embed := out.state
  injective := out.state_injective
  range_iff := by
    intro v
    constructor
    · intro hv
      exact ⟨out.stateEquiv ⟨v,source.part_eq ▸ hv⟩,out.state_stateEquiv _⟩
    · rintro ⟨i,rfl⟩
      rw [←source.part_eq,out.state_part]
  local_arc := fun _ _ e he => source.local_arc out e he
  internal_arc := fun _ _ _ hu hv ha hn => source.internal_arc out hu hv ha hn

end StoredActualBlockInput
end SSSP.Outer
