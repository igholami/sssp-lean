import SSSP.Outer.PreparedNumericPartitionAtoms
import SSSP.Outer.StoredNumericGridCost

/-! Actual grid, numeric part identifiers, and atom graphs retained together for
outer event and hierarchy assembly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  (columns : StoredNumericGridTables prep stars) (base : StoredNumericBaseWitnesses prep stars)

attribute [local irreducible] buildStoredNumericGridPreparation buildPreparedNumericPartitionAtoms

structure PreparedNumericOuterPartitionSource where
  grid : StoredNumericGridPreparation columns base
  parts : PreparedNumericPartitionAtoms grid

noncomputable def buildPreparedNumericOuterPartitionSource : Comp (PreparedNumericOuterPartitionSource columns base) :=
  Comp.bindWith (buildStoredNumericGridPreparation columns base) fun grid _ =>
    let parts := buildPreparedNumericPartitionAtoms grid
    ⟨⟨grid,parts.val⟩,parts.trace⟩

@[simp] theorem buildPreparedNumericOuterPartitionSource_grid :
    (buildPreparedNumericOuterPartitionSource columns base).val.grid=
      (buildStoredNumericGridPreparation columns base).val := rfl

@[simp] theorem buildPreparedNumericOuterPartitionSource_parts :
    (buildPreparedNumericOuterPartitionSource columns base).val.parts=
      (buildPreparedNumericPartitionAtoms (buildStoredNumericGridPreparation columns base).val).val := rfl

 theorem buildPreparedNumericOuterPartitionSource_cost :
    (buildPreparedNumericOuterPartitionSource columns base).cost=
      (buildStoredNumericGridPreparation columns base).cost+
      (buildPreparedNumericPartitionAtoms (buildStoredNumericGridPreparation columns base).val).cost := by
  rw [buildPreparedNumericOuterPartitionSource,Comp.bindWith_cost]
  rfl

 theorem buildPreparedNumericOuterPartitionSource_cost_le :
    ((buildPreparedNumericOuterPartitionSource columns base).cost : ℝ)≤
      ((buildStoredNumericGridPreparation columns base).cost : ℝ)+
      2340*((prep.radial.state.graph.M : ℝ)+(prep.special.size : ℝ)*tau prep.special.size) := by
  rw [buildPreparedNumericOuterPartitionSource_cost,Nat.cast_add]
  exact add_le_add (le_refl _) (buildPreparedNumericPartitionAtoms_cost
    (buildStoredNumericGridPreparation columns base).val)

 theorem buildPreparedNumericOuterPartitionSource_cost_physical
    {G : PosGraph} {T : SpanningTree G.toMultigraph} (hN : (L G.n)^64<G.n)
    (D : OwnerDecomp G T ((L G.n)^64)) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (C_dict C_P d_P : ℕ) (hCP : 1≤C_P) (hdP : 1≤d_P)
    (hdict : cert.dict.length≤C_dict*D.A.card*(L G.n)^2)
    (hP : cert.P≤(C_P : ℝ)*((L G.n : ℝ)^d_P))
    {tables : AuxEdgeTables D cert} (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v)
    {stars : PreparedNumericOuterStars
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val}
    (columns : StoredNumericGridTables
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val stars)
    (base : StoredNumericBaseWitnesses
      (buildStoredOuterGraphPreparation D cert hmst tables tree coordinate hc).val stars) :
    ((buildPreparedNumericOuterPartitionSource columns base).cost : ℝ)≤
      (40000+2*outerGridConstant C_dict (220+d_P+Nat.clog 2 (C_P+2)))*
      ((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  have hg := buildStoredNumericGridPreparation_cost_le hN D cert hmst C_dict C_P d_P hCP hdP hdict hP columns base
  have ha := buildPreparedNumericPartitionAtoms_cost_physical
    (actualStars:=stars) (actualColumns:=columns) (actualBase:=base) tree coordinate hc
    (buildStoredNumericGridPreparation columns base).val
  rw [buildPreparedNumericOuterPartitionSource_cost,Nat.cast_add]
  nlinarith
end SSSP.Outer
