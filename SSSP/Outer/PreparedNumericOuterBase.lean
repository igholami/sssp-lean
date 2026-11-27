import SSSP.Outer.StoredNumericBaseWitnesses

/-! The retained numeric columns and witnessed base sweeps also supply the
public base values; their traces include all native/physical block pullbacks. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  (prep : StoredOuterGraphPreparation D cert hmst tables) (stars : PreparedNumericOuterStars prep)

structure PreparedNumericOuterBase where
  columns : StoredNumericGridTables prep stars
  witnesses : StoredNumericBaseWitnesses prep stars

noncomputable def buildPreparedNumericOuterBase : Comp (PreparedNumericOuterBase prep stars) :=
  Comp.bind (buildStoredNumericGridTables prep stars) fun columns =>
    Comp.map (fun witnesses => ⟨columns,witnesses⟩) (buildStoredNumericBaseWitnesses prep stars columns)

 theorem buildPreparedNumericOuterBase_cost :
    (buildPreparedNumericOuterBase prep stars).cost≤
      96*prep.ordinary.packing.arrays.inverse.size+5*G.n+34*stars.blocks.size+
        72*prep.radial.state.network.arcs.size+98*prep.edges.incidences.records.size+10 := by
  have hc := buildStoredNumericGridTables_cost prep stars
  have hw := buildStoredNumericBaseWitnesses_cost prep stars (buildStoredNumericGridTables prep stars).val
  rw [buildPreparedNumericOuterBase,Comp.bind_cost']
  change (buildStoredNumericGridTables prep stars).cost+
    (buildStoredNumericBaseWitnesses prep stars (buildStoredNumericGridTables prep stars).val).cost≤_
  omega

 theorem ordinaryNumericStates_le : prep.ordinary.packing.arrays.inverse.size≤4*G.n := by
  have hc := Fintype.card_congr prep.ordinary.packing.index
  simp only [Fintype.card_fin] at hc
  rw [←hc]
  exact (outerRadialParams D cert hmst).card_stateVertex_le

 theorem buildPreparedNumericOuterBase_cost_physical
    (tree : StoredOwnerTreeData D) (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v)
    (actualStars : PreparedNumericOuterStars
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val) :
    ((buildPreparedNumericOuterBase
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val actualStars).cost : ℝ)≤
      2000*((G.m : ℝ)+(G.n : ℝ)) := by
  let actualPrep := (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val
  have h := buildPreparedNumericOuterBase_cost actualPrep actualStars
  have ho := ordinaryNumericStates_le actualPrep
  have hb := actualStars.blocks.size_le.trans actualPrep.special.size_le
  have hm := buildStoredOuterGraphPreparation_network_size (hmst:=hmst) (tables:=tables) tree coordinate hc
  have he := actualPrep.edges.incidences.size_le
  have hn := G.n_pos
  have hnat : (buildPreparedNumericOuterBase actualPrep actualStars).cost≤2000*(G.m+G.n) := by
    change (buildPreparedNumericOuterBase actualPrep actualStars).cost≤_ at h
    change actualPrep.radial.state.network.arcs.size≤8*G.m+9*G.n at hm
    omega
  exact_mod_cast hnat
end SSSP.Outer
