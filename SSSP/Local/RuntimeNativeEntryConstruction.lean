import SSSP.Local.RuntimeStateGraphConstruction

/-! Materialize native inward entry identifiers using the actual packed forward
array. The native copy is fixed; its validity is only a proof certificate. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

noncomputable def buildRuntimeNativeEntries (packing : DenseStatePacking P) :
    Comp {entry : Fin G.n → Fin packing.arrays.inverse.size //
      ∀v,entry v=packing.index (P.inNativeState v)} :=
  let table := buildDependentTable (fun v => readDenseStateIndex P packing (P.inNativeState v))
  { val := ⟨fun v => (table.val v).val,fun v => (table.val v).property⟩
    trace := table.trace }

theorem buildRuntimeNativeEntries_cost (packing : DenseStatePacking P) :
    (buildRuntimeNativeEntries P packing).cost=5*G.n := by
  change (buildDependentTable (fun v => readDenseStateIndex P packing (P.inNativeState v))).cost=_
  rw [buildDependentTable_cost]
  simp_rw [readDenseStateIndex_cost,← List.ofFn_eq_map,List.sum_ofFn]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem buildRuntimeNativeEntries_proj (input : PreparedRuntimeRadialGraph P) (v : Fin G.n) :
    (buildRuntimeStateGraph P input).val.graph.proj
      ((buildRuntimeNativeEntries P input.packing).val.val v)=v := by
  rw [(buildRuntimeNativeEntries P input.packing).val.property]
  exact (buildRuntimeStateGraph P input).val.proj_eq (P.inNativeState v)

end SSSP.Local
