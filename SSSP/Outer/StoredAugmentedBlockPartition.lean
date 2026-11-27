import SSSP.Outer.StoredAugmentedBlockPairs
import SSSP.Local.RuntimeBlockConstruction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}

structure StoredAugmentedBlockPartition (data : StoredAugmentedStatePacking D cert hmst ordinary) where
  size : ℕ
  stateBlock : Fin data.size→Fin size
  representative : Fin size→Fin data.size
  representative_eq : ∀b,stateBlock (representative b)=b
  same_iff : ∀x y : AugState D cert hmst,stateBlock (data.index x)=stateBlock (data.index y) ↔ AugInSameBlock D cert hmst x y
  size_le : size≤data.size

/-- Read the actual augmented intrastate pairs, run union-find, pack its
returned representatives, and materialize every dense state-to-block ID. -/
noncomputable def buildStoredAugmentedBlockPartition (network : StoredAugmentedNetwork data) :
    Comp (StoredAugmentedBlockPartition data) := by
  let pairs:=readStoredAugmentedBlockPairs network (List.finRange network.arcs.size)
  let labels:=buildComponentLabels pairs.val
  let reps:=collectComponentRepresentatives labels.val.representative (List.finRange data.size)
  have hfixed : ∀v,v∈reps.val ↔ labels.val.representative v=v := by
    intro v
    simp only [reps,collectComponentRepresentatives_val,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have hmem : ∀v,labels.val.representative v∈reps.val:=fun v=>(hfixed _).mpr (labels.val.idempotent v)
  have hnd : reps.val.Nodup := by
    simp only [reps,collectComponentRepresentatives_val]
    exact (List.nodup_finRange data.size).filter _
  let packing:=packVertices reps.val hnd
  let equiv:=packing.val.equivSubtype hnd
  have hsize : packing.val.inverse.size=reps.val.length := by
    simpa only [Array.length_toList] using congrArg List.length packing.val.inverse_eq
  let first:=data.index (.ord ((outerRadialParams D cert hmst).inNativeState ⟨0,G.n_pos⟩))
  have hnonempty : 0<packing.val.inverse.size := by
    rw [hsize]
    exact List.length_pos_of_mem (hmem first)
  let initial:=Comp.emitN .arrayWrite data.size (fun _ : Fin data.size=>(⟨0,hnonempty⟩ : Fin packing.val.inverse.size))
  let blockId : Fin data.size→Fin packing.val.inverse.size:=fun v=>equiv ⟨labels.val.representative v,hmem v⟩
  let table:=copyRuntimeBlockTable labels.val.representative (fun r=>r∈reps.val) hmem equiv
    (List.finRange data.size) initial.val
  have htable : ∀v,table.val v=blockId v := by
    intro v
    exact (copyRuntimeBlockTable_val labels.val.representative (fun r=>r∈reps.val) hmem equiv
      (List.finRange data.size) initial.val v).trans (if_pos (List.mem_finRange v))
  have hrep : ∀b,table.val packing.val.inverse[b.val]=b := by
    intro b
    rw [htable]
    change equiv ⟨labels.val.representative packing.val.inverse[b.val],hmem _⟩=b
    have he : (⟨labels.val.representative packing.val.inverse[b.val],hmem _⟩ : {r : Fin data.size //r∈reps.val})=equiv.symm b :=
      Subtype.ext ((hfixed _).mp (packing.val.inverse_mem b))
    rw [he,Equiv.apply_symm_apply]
  have hsame : ∀x y : AugState D cert hmst,table.val (data.index x)=table.val (data.index y) ↔ AugInSameBlock D cert hmst x y := by
    intro x y
    rw [htable,htable]
    change equiv _=equiv _ ↔ _
    rw [equiv.injective.eq_iff,Subtype.ext_iff]
    exact (labels.val.same_iff _ _).trans (by
      simpa only [Equiv.symm_apply_apply] using storedAugmentedBlockUnion_iff network (data.index x) (data.index y))
  have hbound : packing.val.inverse.size≤data.size := by
    rw [hsize]
    simpa only [Fintype.card_fin] using hnd.length_le_card
  exact {
    val:=⟨packing.val.inverse.size,table.val,fun b=>packing.val.inverse[b.val],hrep,hsame,hbound⟩
    trace:=pairs.trace++labels.trace++reps.trace++packing.trace++initial.trace++table.trace }

namespace StoredAugmentedBlockPartition
variable (partition : StoredAugmentedBlockPartition data)

/-- This identification of computed IDs with the canonical quotient is proof
only. All graph algorithms address the returned numeric `stateBlock` cache. -/
noncomputable def quotientEquiv : Fin partition.size≃Quotient (augBlockSetoid D cert hmst) :=
  Equiv.ofBijective (fun b=>Quotient.mk (augBlockSetoid D cert hmst) (data.index.symm (partition.representative b))) (by
    constructor
    · intro b c he
      have hh:AugInSameBlock D cert hmst (data.index.symm (partition.representative b))
          (data.index.symm (partition.representative c)):=Quotient.exact he
      have hs:=(partition.same_iff _ _).mpr hh
      simpa only [Equiv.apply_symm_apply,partition.representative_eq] using hs
    · intro q
      refine Quotient.inductionOn q (fun z=>?_)
      refine ⟨partition.stateBlock (data.index z),?_⟩
      apply Quotient.sound
      apply (partition.same_iff _ _).mp
      rw [Equiv.apply_symm_apply,partition.representative_eq])

noncomputable def canonicalEquiv : Fin partition.size≃Fin (augNumBlocks D cert hmst):=
  partition.quotientEquiv.trans (augBlockEquiv D cert hmst)

theorem canonicalEquiv_block (z : AugState D cert hmst) :
    partition.canonicalEquiv (partition.stateBlock (data.index z))=augBlockOf D cert hmst z := by
  change augBlockEquiv D cert hmst (Quotient.mk (augBlockSetoid D cert hmst)
    (data.index.symm (partition.representative (partition.stateBlock (data.index z)))))=
      augBlockEquiv D cert hmst (Quotient.mk (augBlockSetoid D cert hmst) z)
  congr 1
  apply Quotient.sound
  apply (partition.same_iff _ _).mp
  rw [Equiv.apply_symm_apply,partition.representative_eq]
end StoredAugmentedBlockPartition
end SSSP.Outer
