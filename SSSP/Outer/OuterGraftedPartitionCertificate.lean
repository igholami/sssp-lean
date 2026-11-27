import SSSP.Local.ForestBottleneckCertificates
import SSSP.Outer.OuterGraftedPairSemantics
import SSSP.Outer.OuterGraftedForestShape
import SSSP.Outer.OuterGraftedActualOrder
import SSSP.Outer.OuterGraftedCutoffParent

/-! Assemble the partition certificate from actual forest semantics and the
returned part/atom metadata. State/part correspondences are erased correctness
proofs; no hierarchy fields or operation counts are inputs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildOuterGlobalEvents buildClassedJoinForest buildOuterGlobalTerminals
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (threshold : Fin n→WithTop ℝ)
  (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
  (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges)

theorem outerGraftedForest_partition_certificate
    (hcomplete : ∀e∈D.cutEdges,e∈cuts)
    (actual : StateGraph G.toMultigraph) (data : PartitionAtomData actual)
    (states : Fin actual.N≃Fin (outerStateGraph D cert hmst).N)
    (partIds : Fin data.numParts≃Fin parts.size)
    (part_correct : ∀s,partIds (data.partOf s)=parts.part (index ((outerStateEquiv D cert hmst).symm (states s))))
    (scc_correct : ∀(P : ℝ→Prop),P 0 → (∀{a c},a≤c → P c → P a) → ∀s t,
      StateDirSCC actual (fun e => P (actual.len e)) s t ↔
        StateDirSCC (outerStateGraph D cert hmst) (fun e => P ((outerStateGraph D cert hmst).len e)) (states s) (states t))
    (cutoff_origin : ∀q (hq : data.isAtom q=true),
      ∃(B : Fin (outerRadialParams D cert hmst).numBlocks) (ox : StateVertex (outerRadialParams D cert hmst)),
        2≤blockSize (outerRadialParams D cert hmst) B ∧ (outerRadialParams D cert hmst).blockOf ox=B ∧
        parts.part (index (.ord ox))=partIds q ∧ data.atomCutoff q hq≤p.inputs.cutoff B) :
    let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
    ∀out : OuterGraftedForest global,
      PartitionForestCertificate data out.expansion.result.forest out.expansion.result.height
        (fun q => out.expansion.result.terminalLeaf (partIds q)) := by
  let global := (buildOuterGlobalClassForest p index parts threshold hthreshold cuts hcuts).val
  let source := (buildOuterGlobalEvents p index parts global.terminals threshold hthreshold cuts hcuts).val
  change ∀out : OuterGraftedForest global,_
  intro out
  let partLeaf := fun q : Fin data.numParts => out.expansion.result.terminalLeaf (partIds q)
  let leaf := fun s : Fin actual.N => partLeaf (data.partOf s)
  have hinj : Function.Injective global.forest.index.leaf := buildClassedJoinForest_leaf_injective source
  have hleaf : ∀t q,global.forest.index.forest.parent q≠some (global.forest.index.leaf t) :=
    buildClassedJoinForest_leaf_is_leaf source
  have leaf_correct : (fun s : Fin actual.N => out.expansion.result.terminalLeaf
      (parts.part (index ((outerStateEquiv D cert hmst).symm (states s)))))=leaf := by
    funext s
    change out.expansion.result.terminalLeaf _=out.expansion.result.terminalLeaf (partIds (data.partOf s))
    rw [part_correct s]
  have pair : PairBottleneckSemantics actual out.expansion.result.forest out.expansion.result.height leaf := by
    have weighted := (outerGraftedForest_weighted_pair_semantics threshold hthreshold cuts hcuts hcomplete out).pullback_states
      (fun s => states s) scc_correct
    have hp := weighted.toPair
    rw [leaf_correct] at hp
    exact hp
  have cover : ∀q : Fin parts.size,∃s : Fin actual.N,leaf s=out.expansion.result.terminalLeaf q := by
    intro q
    obtain ⟨r,hr⟩ := partIds.surjective q
    obtain ⟨s,hs⟩ := data.partOf_surj r
    exact ⟨s,by change out.expansion.result.terminalLeaf (partIds (data.partOf s))=_;rw [hs,hr]⟩
  have no_part_terminal : ∀C,(∀s,leaf s≠C) → ∀q,out.expansion.result.terminalLeaf q≠C := by
    intro C hn q hq
    obtain ⟨s,hs⟩ := cover q
    exact hn s (hs.trans hq)
  have complete : ∀C,∃s,out.expansion.result.forest.IsAncestor C (leaf s) := by
    intro C
    obtain ⟨q,hq⟩ := out.terminal_descendant C
    obtain ⟨s,hs⟩ := cover q
    exact ⟨s,hs.symm ▸ hq⟩
  have positive : ∀C,(∀s,leaf s≠C) → 0<out.expansion.result.height C := by
    intro C hn
    have hd := out.nonterminal_children C (no_part_terminal C hn)
    have hlength : 0<(children out.expansion.result.forest C).length := by omega
    let child := (children out.expansion.result.forest C)[0]'hlength
    have hm : child∈children out.expansion.result.forest C := List.getElem_mem hlength
    exact outerGraftedForest_parent_positive threshold hthreshold cuts hcuts out child C
      ((mem_children_iff out.expansion.result.forest C child).mp hm)
  have witness : ∀C,(∀s,leaf s≠C) → ∃a b,out.expansion.result.forest.lca (leaf a) (leaf b)=some C := by
    intro C hn
    obtain ⟨a,b,hab⟩ := out.expansion.result.nonterminal_lca_witness C (no_part_terminal C hn)
    obtain ⟨s,hs⟩ := cover a
    obtain ⟨t,ht⟩ := cover b
    exact ⟨s,t,by rw [hs,ht];exact hab⟩
  have spec : ForestBottleneckSpec actual out.expansion.result.forest out.expansion.result.height leaf :=
    forestBottleneckSpecOfPairs _ _ _ complete
      (fun s => out.terminal_zero hinj (partIds (data.partOf s)))
      (outerGraftedForest_parent_strict threshold hthreshold cuts hcuts out)
      (outerGraftedForest_parent_positive threshold hthreshold cuts hcuts out) positive witness pair
  apply spec.partition data
  · intro a b hab
    exact partIds.injective (out.terminal_injective hinj hab)
  · intro q v
    exact out.terminal_leaf hinj hleaf (partIds q) v
  · intro C hn
    have hparts : ∀q,out.expansion.result.terminalLeaf q≠C := by
      intro q hq
      obtain ⟨r,hr⟩ := partIds.surjective q
      exact hn r (by change out.expansion.result.terminalLeaf (partIds r)=C;rw [hr];exact hq)
    have hd := out.nonterminal_children C hparts
    have hs : (children out.expansion.result.forest C).toFinset=
        Finset.univ.filter (fun c => out.expansion.result.forest.parent c=some C) := by
      ext c
      simp only [List.mem_toFinset,mem_children_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    have hc := List.toFinset_card_of_nodup (children_nodup out.expansion.result.forest C)
    rw [hs] at hc
    omega
  · intro C hn
    apply positive C
    intro s
    exact hn (data.partOf s)
  · intro q hq par hp
    obtain ⟨B,ox,hns,hxB,hpart,hcut⟩ := cutoff_origin q hq
    exact hcut.trans (outerGraftedForest_cutoff_le_parent threshold hthreshold cuts hcuts B hns ox hxB
      (partIds q) hpart out par hp)

end SSSP.Outer
