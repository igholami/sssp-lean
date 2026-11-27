import SSSP.Outer.StoredNumericNormalizedForest
import SSSP.Local.ForestAtomCutoffQueryTransfer
import SSSP.Local.ForestBottleneckCertificates
import SSSP.Primitives.TerminalPrunedParentWitness

/-! Assemble the numeric partition certificate from exact query transport,
actual terminal shape and the already proved paper atom cutoffs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  {prelude : StoredNumericGridPreparation columns base} {parts : StoredNumericPartData prelude}
  {global : StoredNumericGlobalClassForest prelude parts}
namespace StoredNumericNormalizedForest
variable (out : StoredNumericNormalizedForest global)

 theorem partition_certificate
    (data : PartitionAtomData prep.radial.state.graph)
    (partIds : Fin data.numParts≃Fin parts.components.size)
    (part_correct : ∀s,partIds (data.partOf s)=parts.components.part s)
    (sourcePair : WeightedPairBottleneckSemantics prep.radial.state.graph out.source.expansion.result.forest
      out.source.expansion.result.height out.source.stateLeaf)
    {r : ℕ} (reference : RootedForest r) (referenceHeight : Fin r→ℝ)
    (referenceLeaf : Fin data.numParts→Fin r)
    (referenceCertificate : PartitionForestCertificate data reference referenceHeight referenceLeaf)
    (queries : ∀u v,
      forestBottleneckValue out.result.forest out.result.height (fun q =>out.result.terminalLeaf (partIds q)) u v=
      forestBottleneckValue reference referenceHeight referenceLeaf u v) :
    PartitionForestCertificate data out.result.forest out.result.height (fun q =>out.result.terminalLeaf (partIds q)) := by
  let partLeaf := fun q : Fin data.numParts =>out.result.terminalLeaf (partIds q)
  let leaf := fun s : Fin prep.special.size =>partLeaf (data.partOf s)
  have leaf_correct : out.stateLeaf=leaf := by
    funext s
    change out.result.terminalLeaf (parts.components.part s)=out.result.terminalLeaf (partIds (data.partOf s))
    rw [part_correct]
  have pair : PairBottleneckSemantics prep.radial.state.graph out.result.forest out.result.height leaf := by
    have hp := (out.weighted_pair sourcePair).toPair
    rw [leaf_correct] at hp
    exact hp
  have cover : ∀q : Fin parts.components.size,∃s,leaf s=out.result.terminalLeaf q := by
    intro q
    obtain ⟨p,hp⟩ := partIds.surjective q
    obtain ⟨s,hs⟩ := data.partOf_surj p
    exact ⟨s,by change out.result.terminalLeaf (partIds (data.partOf s))=_;rw [hs,hp]⟩
  have free : ∀C,(∀s,leaf s≠C)→∀q,out.result.terminalLeaf q≠C := by
    intro C hn q hq
    obtain ⟨s,hs⟩ := cover q
    exact hn s (hs.trans hq)
  have complete : ∀C,∃s,out.result.forest.IsAncestor C (leaf s) := by
    intro C
    obtain ⟨q,hq⟩ := out.terminal_descendant C
    obtain ⟨s,hs⟩ := cover q
    exact ⟨s,hs.symm ▸ hq⟩
  have positive : ∀C,(∀s,leaf s≠C)→0<out.result.height C := by
    intro C hn
    have hd := out.nonterminal_children C (free C hn)
    have hlen : 0<(children out.result.forest C).length := by omega
    let child := (children out.result.forest C)[0]'hlen
    have hm : child∈children out.result.forest C := List.getElem_mem hlen
    exact out.parent_positive child C ((mem_children_iff out.result.forest C child).mp hm)
  have witness : ∀C,(∀s,leaf s≠C)→∃s t,out.result.forest.lca (leaf s) (leaf t)=some C := by
    intro C hn
    obtain ⟨a,b,hab⟩ := out.result.nonterminal_lca_witness C (free C hn)
    obtain ⟨s,hs⟩ := cover a
    obtain ⟨t,ht⟩ := cover b
    exact ⟨s,t,by rw [hs,ht];exact hab⟩
  have spec : ForestBottleneckSpec prep.radial.state.graph out.result.forest out.result.height leaf :=
    forestBottleneckSpecOfPairs _ _ _ complete (fun s =>out.terminal_zero _)
      (out.parent_strict sourcePair.toPair) out.parent_positive positive witness pair
  apply spec.partition data
  · intro a b hab
    exact partIds.injective (out.terminal_injective hab)
  · intro q v
    exact out.terminal_leaf (partIds q) v
  · intro C hn
    have hparts : ∀q,out.result.terminalLeaf q≠C := by
      intro q hq
      obtain ⟨p,hp⟩ := partIds.surjective q
      exact hn p (by change out.result.terminalLeaf (partIds p)=C;rw [hp];exact hq)
    have hd := out.nonterminal_children C hparts
    have heq : (children out.result.forest C).toFinset=Finset.univ.filter (fun c =>out.result.forest.parent c=some C) := by
      ext c
      simp only [List.mem_toFinset,mem_children_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    have hc := List.toFinset_card_of_nodup (children_nodup out.result.forest C)
    rw [heq] at hc
    omega
  · intro C hn
    apply positive C
    intro s
    exact hn (data.partOf s)
  · intro q hq par hp
    apply atomCutoff_le_parent_of_queries data reference referenceHeight referenceLeaf referenceCertificate
      out.result.forest out.result.height partLeaf ?_ queries q hq par hp
    intro p node hparent
    obtain ⟨v,hne,hlca⟩ := out.result.leaf_parent_witness out.terminal_injective out.terminal_leaf (partIds p) node hparent
    refine ⟨partIds.symm v,?_,?_⟩
    · intro he
      have hh : v=partIds p := by simpa only [Equiv.apply_symm_apply] using congrArg partIds he
      exact hne hh.symm
    · simpa only [partLeaf,Equiv.apply_symm_apply] using hlca
end StoredNumericNormalizedForest
end SSSP.Outer
