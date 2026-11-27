import SSSP.Outer.OuterAtoms
import SSSP.Outer.StoredOuterPartEdges
import SSSP.Outer.StoredAugmentedNetwork
import SSSP.Primitives.PartitionMaterialization

/-! Computed outer subthreshold components and materialized member/arc lists.
All operational part IDs come from returned union-find and packing arrays.
Canonical quotient identifiers occur only in correspondence certificates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
    (ctx : OuterGridCtx D cert hmst)

structure StoredOuterPartPartition {n : ℕ} (index : AugState D cert hmst ≃ Fin n) where
  size : ℕ
  part : Fin n → Fin size
  representative : Fin size → Fin n
  representative_part : ∀p,part (representative p) = p
  same_iff : ∀u v,part u = part v ↔
    SameOuterPart D cert hmst ctx (outerStateEquiv D cert hmst (index.symm u))
      (outerStateEquiv D cert hmst (index.symm v))
  size_le : size ≤ n

noncomputable def buildStoredOuterPartPartition {n : ℕ}
    (index : AugState D cert hmst ≃ Fin n) : Comp (StoredOuterPartPartition ctx index) := by
  let edges := buildStoredOuterPartEdges D cert hmst ctx index
  let components := buildDenseComponentPartition edges.val
  exact {
    val := {
      size := components.val.size
      part := components.val.part
      representative := components.val.representative
      representative_part := components.val.representative_part
      same_iff := fun u v => (components.val.same_iff u v).trans
        (storedOuterPartUnion_iff D cert hmst ctx index u v)
      size_le := components.val.size_le }
    trace := edges.trace++components.trace }

namespace StoredOuterPartPartition
variable {ctx} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
    (partition : StoredOuterPartPartition ctx index)

/-- The quotient equivalence is used in proofs; runtime uses `partition.part`. -/
noncomputable def quotientEquiv : Fin partition.size ≃ Quotient (outerPartSetoid D cert hmst ctx) :=
  Equiv.ofBijective
    (fun p => Quotient.mk (outerPartSetoid D cert hmst ctx)
      (outerStateEquiv D cert hmst (index.symm (partition.representative p)))) (by
    constructor
    · intro p q hpq
      have hs := (partition.same_iff _ _).mpr (Quotient.exact hpq)
      simpa only [partition.representative_part] using hs
    · intro q
      refine Quotient.inductionOn q (fun u => ?_)
      refine ⟨partition.part (index ((outerStateEquiv D cert hmst).symm u)),?_⟩
      apply Quotient.sound
      have hs := (partition.same_iff
        (partition.representative (partition.part (index ((outerStateEquiv D cert hmst).symm u))))
        (index ((outerStateEquiv D cert hmst).symm u))).mp (partition.representative_part _)
      change SameOuterPart D cert hmst ctx _ u
      simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hs)

noncomputable def canonicalEquiv : Fin partition.size ≃ Fin (outerNumParts D cert hmst ctx) :=
  partition.quotientEquiv.trans (outerPartEquiv D cert hmst ctx)

theorem canonicalEquiv_part (u : Fin n) :
    partition.canonicalEquiv (partition.part u) =
      outerPartOf D cert hmst ctx (outerStateEquiv D cert hmst (index.symm u)) := by
  change outerPartOf D cert hmst ctx
    (outerStateEquiv D cert hmst (index.symm (partition.representative (partition.part u)))) = _
  apply (outerPartOf_eq_iff D cert hmst ctx _ _).mpr
  exact (partition.same_iff _ _).mp (partition.representative_part _)

end StoredOuterPartPartition

variable {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
    {data : StoredAugmentedStatePacking D cert hmst ordinary}

structure StoredOuterParts (network : StoredAugmentedNetwork data) where
  partition : StoredOuterPartPartition ctx data.index
  records : MaterializedPartition data.size network.arcs.size partition.size
  vertices_mem : ∀p v,v ∈ records.vertices p ↔ partition.part v = p
  arcs_mem : ∀p e,e ∈ records.arcs p ↔
    partition.part network.arcs[e.val].source = p ∧
      partition.part network.arcs[e.val].target = p ∧
      network.arcs[e.val].source ≠ network.arcs[e.val].target

noncomputable def buildStoredOuterParts (network : StoredAugmentedNetwork data) :
    Comp (StoredOuterParts ctx network) :=
  Comp.bind (buildStoredOuterPartPartition ctx data.index) fun partition =>
    let records := materializePartition
      (fun e : Fin network.arcs.size => network.arcs[e.val].source)
      (fun e : Fin network.arcs.size => network.arcs[e.val].target) partition.part
    { val := {
        partition := partition
        records := records.val
        vertices_mem := materializePartition_mem_vertices _ _ _
        arcs_mem := materializePartition_mem_arcs _ _ _ }
      trace := records.trace }

 theorem buildStoredOuterParts_cost (network : StoredAugmentedNetwork data) :
    (buildStoredOuterParts ctx network).cost ≤
      (buildStoredOuterPartPartition ctx data.index).cost+6*data.size+14*network.arcs.size := by
  let partition := (buildStoredOuterPartPartition ctx data.index).val
  have hc := materializePartition_cost
    (fun e : Fin network.arcs.size => network.arcs[e.val].source)
    (fun e : Fin network.arcs.size => network.arcs[e.val].target) partition.part
  have hs := partition.size_le
  simp only [buildStoredOuterParts,Comp.bind_cost']
  change (buildStoredOuterPartPartition ctx data.index).cost+
    (materializePartition (fun e : Fin network.arcs.size => network.arcs[e.val].source)
      (fun e : Fin network.arcs.size => network.arcs[e.val].target) partition.part).cost ≤ _
  change partition.size ≤ data.size at hs
  omega

end SSSP.Outer
