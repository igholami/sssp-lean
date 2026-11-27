import SSSP.Outer.StoredActualBlockInput
import SSSP.Outer.StoredMacroFreeWeightedWalks
import SSSP.Outer.AugmentedBlockGeometry
import SSSP.Local.StoredPartitionAtomPaths

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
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

theorem nonempty : 1≤out.graph.n := by
  have hp : source.input.part (blocks.representative B)=B := by
    rw [source.part_eq,blocks.representative_eq]
  have hh := (out.stateEquiv ⟨blocks.representative B,hp⟩).isLt
  omega

theorem lift_internal {x y : Fin state.graph.N} {w : ℝ}
    (hx : source.input.part x=B) (hy : source.input.part y=B)
    (ha : (y,w)∈(storedMacroFreeWeightedGraph state.network).adj x) :
    out.graph.Reachable (out.stateEquiv ⟨x,hx⟩) (out.stateEquiv ⟨y,hy⟩) := by
  by_cases heq : x=y
  · subst y
    exact out.graph.reachable_refl _
  obtain ⟨e,hs,ht,hm,hw⟩ := (buildStoredMacroFreeWeightedGraph_mem state.network x y w).mp ha
  change state.graph.src e=x at hs
  change state.graph.dst e=y at ht
  have he : e∈source.input.arcs B := source.complete B e hm
    (by rw [hs];exact source.part_eq ▸ hx) (by rw [ht];exact source.part_eq ▸ hy) (by simpa only [hs,ht] using heq)
  obtain ⟨j,hstep,_⟩ := out.arc_step e he hs ht hx hy
  exact ⟨.cons j hstep (.nil _)⟩

theorem connected : ∀x y : Fin out.graph.n,out.graph.Reachable x y := by
  intro x y
  have hx := out.state_part x
  have hy := out.state_part y
  have hb : AugInSameBlock D cert hmst (data.index.symm (out.state x)) (data.index.symm (out.state y)) := by
    apply (blocks.same_iff _ _).mp
    simp only [Equiv.apply_symm_apply]
    rw [←source.part_eq,hx,hy]
  have lift : ∀{a z : AugState D cert hmst}, AugInSameBlock D cert hmst a z →
      ∀(ha : source.input.part (data.index a)=B),
      ∃hz : source.input.part (data.index z)=B,
        out.graph.Reachable (out.stateEquiv ⟨data.index a,ha⟩) (out.stateEquiv ⟨data.index z,hz⟩) := by
    intro a z reach
    induction reach with
    | refl => intro ha;exact ⟨ha,out.graph.reachable_refl _⟩
    | @tail z t reach edge ih =>
      intro ha
      obtain ⟨hz,hreach⟩ := ih ha
      obtain ⟨oz,ot,i,rfl,rfl,hi⟩ := edge
      have same : AugInSameBlock D cert hmst (.ord oz) (.ord ot) :=
        Relation.ReflTransGen.single ⟨oz,ot,i,rfl,rfl,hi⟩
      have ht : source.input.part (data.index (.ord ot))=B := by
        rw [source.part_eq] at hz ⊢
        exact ((blocks.same_iff _ _).mpr same).symm.trans hz
      have harc : AugHasArc D cert hmst (.ord oz) (.ord ot) (.ord (.intrastate i)) := ⟨oz,ot,rfl,rfl,hi⟩
      have hw := (storedMacroFreeWeightedGraph_mem_augmented state.network (.ord oz) (.ord ot) _).mpr
        ⟨.ord (.intrastate i),harc,rfl,rfl⟩
      exact ⟨ht,out.graph.reachable_trans hreach (source.lift_internal out hz ht hw)⟩
  have hxx : source.input.part (data.index (data.index.symm (out.state x)))=B := by simpa using hx
  obtain ⟨hyy,hreach⟩ := lift hb hxx
  have ex : out.stateEquiv ⟨data.index (data.index.symm (out.state x)),hxx⟩=x := by
    apply out.state_injective
    simp only [out.state_stateEquiv,Equiv.apply_symm_apply]
  have ey : out.stateEquiv ⟨data.index (data.index.symm (out.state y)),hyy⟩=y := by
    apply out.state_injective
    simp only [out.state_stateEquiv,Equiv.apply_symm_apply]
  exact ex ▸ ey ▸ hreach

end StoredActualBlockInput
end SSSP.Outer
