import SSSP.Primitives.ComponentLabels
import SSSP.Primitives.PackedVertexEquiv
import SSSP.Primitives.DependentTableValues

/-! Dense component identifiers are computed by union-find, representative
collection, and a packed inverse array. Relation certificates are proof only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure DenseComponentPartition {n : ℕ} (edges : List (Fin n × Fin n)) where
  size : ℕ
  part : Fin n → Fin size
  representative : Fin size → Fin n
  representative_part : ∀p, part (representative p) = p
  same_iff : ∀u v, part u = part v ↔ ufEquiv (edges.map (fun p => UFOp.union p.1 p.2)) u v
  size_le : size ≤ n

noncomputable def buildDenseComponentPartition {n : ℕ}
    (edges : List (Fin n × Fin n)) : Comp (DenseComponentPartition edges) := by
  let labels := buildComponentLabels edges
  let reps := collectComponentRepresentatives labels.val.representative (List.finRange n)
  have hfixed : ∀v,v ∈ reps.val ↔ labels.val.representative v = v := by
    intro v
    simp only [reps,collectComponentRepresentatives_val,List.mem_filter,List.mem_finRange,
      true_and,decide_eq_true_eq]
  have hmem : ∀v,labels.val.representative v ∈ reps.val :=
    fun v => (hfixed _).mpr (labels.val.idempotent v)
  have hnd : reps.val.Nodup := by
    rw [collectComponentRepresentatives_val]
    exact (List.nodup_finRange n).filter _
  let packing := packVertices reps.val hnd
  let equiv := packing.val.equivSubtype hnd
  let readID := fun v : Fin n =>
    let root := Comp.emit .arrayRead (labels.val.representative v)
    let identifier := Comp.emit .arrayRead (equiv ⟨root.val,hmem v⟩)
    (⟨identifier.val,root.trace++identifier.trace⟩ : Comp (Fin packing.val.inverse.size))
  let table := buildDependentTable readID
  have htable : ∀v,table.val v = equiv ⟨labels.val.representative v,hmem v⟩ := by
    intro v
    exact buildDependentTable_val readID v
  have hsize : packing.val.inverse.size = reps.val.length := by
    simpa only [Array.length_toList] using congrArg List.length packing.val.inverse_eq
  have hrep : ∀p,table.val packing.val.inverse[p.val] = p := by
    intro p
    rw [htable]
    have he : (⟨labels.val.representative packing.val.inverse[p.val],hmem _⟩ :
        {r : Fin n //r ∈ reps.val}) = equiv.symm p :=
      Subtype.ext ((hfixed _).mp (packing.val.inverse_mem p))
    rw [he,Equiv.apply_symm_apply]
  exact {
    val := {
      size := packing.val.inverse.size
      part := table.val
      representative := fun p => packing.val.inverse[p.val]
      representative_part := hrep
      same_iff := by
        intro u v
        rw [htable,htable,equiv.injective.eq_iff,Subtype.ext_iff]
        exact labels.val.same_iff u v
      size_le := by
        rw [hsize]
        simpa only [Fintype.card_fin] using hnd.length_le_card }
    trace := labels.trace++reps.trace++packing.trace++table.trace }

theorem buildDenseComponentPartition_cost {n : ℕ} (hn : 1 ≤ n)
    (edges : List (Fin n × Fin n)) :
    ((buildDenseComponentPartition edges).cost : ℝ) ≤
      130 * ((edges.length : ℝ)+(n : ℝ)*tau n) := by
  let labels := buildComponentLabels edges
  let reps := collectComponentRepresentatives labels.val.representative (List.finRange n)
  have hr := collectComponentRepresentatives_cost labels.val.representative (List.finRange n)
  simp only [List.length_finRange] at hr
  have hnd : reps.val.Nodup := by
    rw [collectComponentRepresentatives_val]
    exact (List.nodup_finRange n).filter _
  have hlen : reps.val.length ≤ n := by
    simpa only [Fintype.card_fin] using hnd.length_le_card
  have hp := packVertices_cost reps.val hnd
  have hc := buildComponentLabels_cost hn edges
  have ht : (buildDenseComponentPartition edges).cost ≤ labels.cost+3*n+(2*n+4*n)+4*n := by
    unfold buildDenseComponentPartition
    simp only [Comp.cost,List.length_append]
    change labels.cost+reps.cost+(packVertices reps.val _).cost+(buildDependentTable _).cost ≤ _
    rw [packVertices_cost,buildDependentTable_cost]
    simp only [Comp.cost,Comp.emit,List.length_append,List.length_cons,List.length_nil,
      List.map_const',List.sum_replicate,List.length_finRange]
    change labels.cost+reps.cost+(2*n+4*reps.val.length)+(2*n+n*2) ≤
      labels.cost+3*n+(2*n+4*n)+4*n
    change reps.cost ≤ 3*n at hr
    omega
  have htR : ((buildDenseComponentPartition edges).cost : ℝ) ≤ (labels.cost : ℝ)+13*(n : ℝ) := by
    have htN : (buildDenseComponentPartition edges).cost ≤ labels.cost+13*n := by omega
    exact_mod_cast htN
  have hτ := tau_ge_two n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ edges.length := Nat.cast_nonneg _
  change (labels.cost : ℝ) ≤ _ at hc
  nlinarith

end SSSP.Primitives
