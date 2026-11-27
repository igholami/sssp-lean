import SSSP.Local.RuntimeStateGraphConstruction
import SSSP.Local.StateArcEnumerationSize

/-! Paper state and arc cardinality bounds for the actual computed arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {P : RadialParams G} {input : PreparedRuntimeRadialGraph P}

theorem ConstructedRuntimeStateGraph.states_le (output : ConstructedRuntimeStateGraph P input) :
    output.graph.N≤4*G.n := by
  have he := Fintype.card_congr output.stateIndex
  simp only [Fintype.card_fin] at he
  rw [← he]
  exact P.card_stateVertex_le

theorem ConstructedRuntimeStateGraph.copies_le (output : ConstructedRuntimeStateGraph P input) (v : Fin G.n) :
    (Finset.univ.filter fun x : Fin output.graph.N => output.graph.proj x=v).card≤4 := by
  let f : Fin output.graph.N → Fin 4 := fun x => copyKindEquiv (output.stateIndex.symm x).val.2
  have hp : ∀x,output.graph.proj x=P.statePhys (output.stateIndex.symm x) := by
    intro x
    simpa only [Equiv.apply_symm_apply] using output.proj_eq (output.stateIndex.symm x)
  have hcard := Finset.card_le_card_of_injOn f
    (s:=Finset.univ.filter fun x : Fin output.graph.N => output.graph.proj x=v)
    (t:=(Finset.univ : Finset (Fin 4))) (fun _ _ => Finset.mem_univ _)
    (fun x hx y hy hxy => by
      have hpx : (output.stateIndex.symm x).val.1=v := (hp x).symm.trans (Finset.mem_filter.mp hx).2
      have hpy : (output.stateIndex.symm y).val.1=v := (hp y).symm.trans (Finset.mem_filter.mp hy).2
      have hk : (output.stateIndex.symm x).val.2=(output.stateIndex.symm y).val.2 :=
        copyKindEquiv.injective hxy
      apply output.stateIndex.symm.injective
      exact Subtype.ext (Prod.ext (hpx.trans hpy.symm) hk))
  simpa only [Finset.card_univ,Fintype.card_fin] using hcard

theorem buildRuntimeStateGraph_arcs_le (P : RadialParams G) (tables : StoredRadialTables P) :
    (buildRuntimeStateGraph P (prepareRuntimeRadialGraph P tables).val).val.graph.M≤8*G.m+2*G.n := by
  rw [(buildRuntimeStateGraph P (prepareRuntimeRadialGraph P tables).val).val.m_eq]
  exact enumerateStoredStateArcs_length_tight P tables

theorem buildRuntimeStateGraph_cost_linear (P : RadialParams G) (tables : StoredRadialTables P) :
    (buildRuntimeStateGraph P (prepareRuntimeRadialGraph P tables).val).cost≤152*G.m+42*G.n := by
  let input := (prepareRuntimeRadialGraph P tables).val
  have hn := (buildRuntimeStateGraph P input).val.states_le
  rw [(buildRuntimeStateGraph P input).val.n_eq] at hn
  have hm := enumerateStoredStateArcs_length_tight P tables
  change input.arcs.length≤8*G.m+2*G.n at hm
  have hc := buildRuntimeStateGraph_cost P input
  change (buildRuntimeStateGraph P input).cost≤_
  omega

end SSSP.Local
