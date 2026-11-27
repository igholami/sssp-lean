import SSSP.Outer.StoredActualAtomSemantics
import SSSP.Outer.StoredAugmentedGraphWalks
import SSSP.Local.StateSCCRestrictedPaths
import SSSP.Local.StoredPartitionAtomData
import SSSP.Local.StoredPartitionAtomPaths

/-! Shortness of actual atom graphs follows from the established outer join
semantics. Scalar cutoff equalities below are erased correctness certificates
for the cutoff values actually read by the provider. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  {ctx : OuterGridCtx D cert hmst} {state : StoredAugmentedStateGraph data}
namespace StoredActualAtomInput
variable (out : StoredActualAtomInput ctx state)

 theorem same_part_join_at_cutoff (p : Fin out.parts.partition.size)
    (hp : 2≤(out.input.packing.inverse p).size) (s t : Fin state.graph.N)
    (hs : out.input.part s=p) (ht : out.input.part t=p) :
    OuterJoinConnected D cert hmst
      (· < outerAtomCutoff D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp))
      (data.index.symm s) (data.index.symm t) := by
  let cp := out.canonicalPart p
  let hp' := (out.isAtom_iff p).mp hp
  let B := outerAtomBlock D cert hmst ctx cp hp'
  have blockSpec := outerAtomBlock_spec D cert hmst ctx cp hp'
  have hs' : outerPartOf D cert hmst ctx (out.canonicalState s)=cp := by
    rw [←out.canonicalPart_of_state,hs]
  have ht' : outerPartOf D cert hmst ctx (out.canonicalState t)=cp := by
    rw [←out.canonicalPart_of_state,ht]
  obtain ⟨os,hos,hsB⟩ := blockSpec.2.1 _ hs'
  obtain ⟨ot,hot,htB⟩ := blockSpec.2.1 _ ht'
  have hsState : data.index.symm s=.ord os := by
    change (outerStateEquiv D cert hmst).symm ((outerStateEquiv D cert hmst) (data.index.symm s))=.ord os at hos
    rw [Equiv.symm_apply_apply] at hos
    exact hos
  have htState : data.index.symm t=.ord ot := by
    change (outerStateEquiv D cert hmst).symm ((outerStateEquiv D cert hmst) (data.index.symm t))=.ord ot at hot
    rw [Equiv.symm_apply_apply] at hot
    exact hot
  have same := (outerPartOf_eq_iff D cert hmst ctx _ _).mp (hs'.trans ht'.symm)
  rw [hsState,htState]
  change OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord os) (.ord ot)
  rcases same with heq | ⟨B',os',ot',hns,hos',hot',hsB',htB',join⟩
  · have hst : os=ot := AugState.ord.inj (hos.symm.trans (by rw [heq];exact hot))
    subst ot
    exact Relation.ReflTransGen.refl
  · have hss : os=os' := AugState.ord.inj (hos.symm.trans hos')
    have htt : ot=ot' := AugState.ord.inj (hot.symm.trans hot')
    subst os'
    subst ot'
    have hBB : B=B' := hsB.symm.trans hsB'
    rw [←hBB] at join
    exact join

 theorem same_part_scc_at_cutoff (p : Fin out.parts.partition.size)
    (hp : 2≤(out.input.packing.inverse p).size) (s t : Fin state.graph.N)
    (hs : out.input.part s=p) (ht : out.input.part t=p) :
    StateDirSCC state.graph
      (fun e => state.graph.len e < outerAtomCutoff D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp)) s t := by
  have positive := outerAtomCutoff_pos D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp)
  have join := out.same_part_join_at_cutoff p hp s t hs ht
  have scc := (outer_threshold_join_iff_scc D cert hmst positive (fun hab hlt => hab.trans_lt hlt) _ _).mp join
  have actual := (state.threshold_scc_iff _ positive (fun hab hlt => hab.trans_lt hlt) _ _).mpr scc
  simpa only [Equiv.apply_symm_apply] using actual

 theorem part_contains_cutoff_scc (p : Fin out.parts.partition.size)
    (hp : 2≤(out.input.packing.inverse p).size) (s : Fin state.graph.N) (hs : out.input.part s=p)
    (z : Fin state.graph.N)
    (scc : StateDirSCC state.graph
      (fun e => state.graph.len e < outerAtomCutoff D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp)) s z) :
    out.input.part z=p := by
  let cp := out.canonicalPart p
  let hp' := (out.isAtom_iff p).mp hp
  let B := outerAtomBlock D cert hmst ctx cp hp'
  have blockSpec := outerAtomBlock_spec D cert hmst ctx cp hp'
  have positive := outerAtomCutoff_pos D cert hmst ctx cp hp'
  have hs' : outerPartOf D cert hmst ctx (out.canonicalState s)=cp := by
    rw [←out.canonicalPart_of_state,hs]
  obtain ⟨os,hos,hsB⟩ := blockSpec.2.1 _ hs'
  have hsState : data.index.symm s=.ord os := by
    change (outerStateEquiv D cert hmst).symm ((outerStateEquiv D cert hmst) (data.index.symm s))=.ord os at hos
    rw [Equiv.symm_apply_apply] at hos
    exact hos
  have actual : StateDirSCC state.graph
      (fun e => state.graph.len e < outerAtomCutoff D cert hmst ctx cp hp')
      (data.index (data.index.symm s)) (data.index (data.index.symm z)) := by simpa using scc
  have aug := (state.threshold_scc_iff _ positive (fun hab hlt => hab.trans_lt hlt) _ _).mp actual
  have join := (outer_threshold_join_iff_scc D cert hmst positive (fun hab hlt => hab.trans_lt hlt) _ _).mpr aug
  rw [hsState] at join
  change OuterJoinConnected D cert hmst (· < ctx.blkCutoff B) (.ord os) (data.index.symm z) at join
  obtain ⟨oz,hzState,hzB⟩ := outerJoinConnected_block_isol D cert hmst
    (fun y hy th hth => outer_no_join_below_cutoff D cert hmst (ctx.blkCutoff_le_scale B) hy hth) hsB join
  have same : SameOuterPart D cert hmst ctx (out.canonicalState s) (out.canonicalState z) :=
    Or.inr ⟨B,os,oz,blockSpec.1,hos,
      by
        change (outerStateEquiv D cert hmst).symm ((outerStateEquiv D cert hmst) (data.index.symm z))=.ord oz
        rw [Equiv.symm_apply_apply]
        exact hzState,
      hsB,hzB,by simpa only [hzState] using join⟩
  apply out.canonicalPart.injective
  rw [out.canonicalPart_of_state]
  exact ((outerPartOf_eq_iff D cert hmst ctx _ _).mpr same).symm.trans hs'

 theorem thresholdCertificate (cutoff : Fin out.parts.partition.size → ℝ)
    (correct : ∀p (hp : 2≤(out.input.packing.inverse p).size),cutoff p=
      outerAtomCutoff D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp)) :
    AtomThresholdCertificate out.input cutoff := by
  apply AtomThresholdCertificate.ofStateReach out.input cutoff
  · intro p hp
    rw [correct p hp]
    exact outerAtomCutoff_pos D cert hmst ctx _ _
  · intro p hp e he
    exact out.internal_arc_positive p e he
  · intro p hp s t hs ht
    have scc := out.same_part_scc_at_cutoff p hp s t hs ht
    have restricted := stateDirReach_restrict_region scc (fun v => out.input.part v=p)
      (out.part_contains_cutoff_scc p hp s hs)
    have clean := stateDirReach_removeLoops restricted
    apply stateDirReach_mono (P:=fun e =>
      (state.graph.len e < outerAtomCutoff D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp) ∧
        out.input.part (state.graph.src e)=p ∧ out.input.part (state.graph.dst e)=p) ∧ state.graph.src e≠state.graph.dst e) _ clean
    intro e he
    exact ⟨out.complete p e he.1.2.1 he.1.2.2 he.2,by rw [correct p hp];exact he.1.1⟩

noncomputable def buildActualPartitionAtomData
    (readCutoff : Fin out.parts.partition.size → Comp ℝ)
    (correct : ∀p (hp : 2≤(out.input.packing.inverse p).size),(readCutoff p).val=
      outerAtomCutoff D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp)) :
    Comp (PartitionAtomData state.graph) :=
  out.input.buildPartitionAtomData readCutoff
    (out.thresholdCertificate (buildDependentTable readCutoff).val (fun p hp => by
      rw [buildDependentTable_val];exact correct p hp)) out.complete out.arcs_nodup

 theorem buildActualPartitionAtomData_cost
    (readCutoff : Fin out.parts.partition.size → Comp ℝ)
    (correct : ∀p (hp : 2≤(out.input.packing.inverse p).size),(readCutoff p).val=
      outerAtomCutoff D cert hmst ctx (out.canonicalPart p) ((out.isAtom_iff p).mp hp)) :
    ((out.buildActualPartitionAtomData readCutoff correct).cost : ℝ)≤
      ((buildDependentTable readCutoff).cost : ℝ)+2100*((state.graph.M : ℝ)+(state.graph.N : ℝ)*tau state.graph.N) :=
  out.input.buildPartitionAtomData_cost readCutoff _ out.complete out.arcs_nodup

end StoredActualAtomInput
end SSSP.Outer
