import SSSP.Local.StoredArcClassifier
import SSSP.Primitives.DependentTable

/-! Compute scaled coordinates, pivot bits and radial edge flags from retained
coordinate and macro-edge arrays. Native-shell construction is a later stage. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure StoredRadialCoordinateInput where
  coordinate : Fin G.n → ℝ
  coordinate_eq : ∀v,coordinate v=P.coord v
  macroFlag : Fin G.m → Bool
  macro_eq : ∀e,macroFlag e=P.isMacro e

structure StoredRadialVertexScalar (v : Fin G.n) where
  scaled : ℝ
  scaled_eq : scaled=(P.K : ℝ)^2*P.coord v
  pivot : Bool
  pivot_eq : pivot=true ↔ v∈P.pivots

noncomputable def readStoredRadialVertexScalar (input : StoredRadialCoordinateInput P) (v : Fin G.n) :
    Comp (StoredRadialVertexScalar P v) := by
  let coordinate := Comp.emit .arrayRead (input.coordinate v)
  let scaled := Comp.doubleReal (2*P.logK) coordinate.val
  let pivot := Comp.realLe coordinate.val 0
  have hs : scaled.val=(P.K : ℝ)^2*P.coord v := by
    rw [Comp.doubleReal_val]
    change (2 : ℝ)^(2*P.logK)*input.coordinate v=(P.K : ℝ)^2*P.coord v
    rw [input.coordinate_eq]
    congr 1
    rw [RadialParams.K,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm]
  have hp : pivot.val=true ↔ v∈P.pivots := by
    change decide (input.coordinate v≤0)=true ↔ _
    rw [decide_eq_true_eq,input.coordinate_eq]
    constructor
    · intro h
      exact (P.coord_eq_zero_iff v).mp (le_antisymm h (P.coord_nonneg v))
    · intro h
      rw [(P.coord_eq_zero_iff v).mpr h]
  exact
    { val :=
        { scaled := scaled.val
          scaled_eq := hs
          pivot := pivot.val
          pivot_eq := hp }
      trace := coordinate.trace++scaled.trace++pivot.trace++List.replicate 2 .arrayWrite }

theorem readStoredRadialVertexScalar_cost (input : StoredRadialCoordinateInput P) (v : Fin G.n) :
    (readStoredRadialVertexScalar P input v).cost=10*P.logK+6 := by
  unfold readStoredRadialVertexScalar
  simp only [Comp.cost,List.length_append,List.length_replicate]
  change 1+(Comp.doubleReal (2*P.logK) _).cost+1+2=_
  rw [Comp.doubleReal_cost]
  omega

structure StoredRadialEdgeFlags (e : Fin G.m) where
  near : Bool
  near_eq : near=P.isNearRadial e
  far : Bool
  far_eq : far=P.isFarPosRadial e
  radial : Bool
  radial_eq : radial=P.isPivotRadial e

noncomputable def readStoredRadialEdgeFlags (input : StoredRadialCoordinateInput P)
    (vertices : ∀v,StoredRadialVertexScalar P v) (e : Fin G.m) : Comp (StoredRadialEdgeFlags P e) := by
  let u := Comp.emit .arrayRead (G.u e)
  let v := Comp.emit .arrayRead (G.v e)
  let macroRead := Comp.emit .arrayRead (input.macroFlag e)
  let cu := Comp.emit .arrayRead (input.coordinate u.val)
  let cv := Comp.emit .arrayRead (input.coordinate v.val)
  let su := Comp.emit .arrayRead (vertices u.val).scaled
  let sv := Comp.emit .arrayRead (vertices v.val).scaled
  let pu := Comp.emit .arrayRead (vertices u.val).pivot
  let pv := Comp.emit .arrayRead (vertices v.val).pivot
  let positiveU := Comp.realLt 0 cu.val
  let positiveV := Comp.realLt 0 cv.val
  let uv := Comp.realLe cu.val sv.val
  let vu := Comp.realLe cv.val su.val
  let near := Comp.emitN .wordBit 5 (!macroRead.val && positiveU.val && positiveV.val && uv.val && vu.val)
  let far := Comp.emitN .wordBit 5 (!macroRead.val && positiveU.val && positiveV.val && !near.val)
  let radial := Comp.emitN .wordBit 3 (!macroRead.val && (pu.val || pv.val))
  have hn : near.val=P.isNearRadial e := by
    apply Bool.eq_iff_iff.mpr
    change (!input.macroFlag e && decide (0 < input.coordinate (G.u e)) &&
      decide (0 < input.coordinate (G.v e)) && decide (input.coordinate (G.u e)≤(vertices (G.v e)).scaled) &&
      decide (input.coordinate (G.v e)≤(vertices (G.u e)).scaled))=true ↔ _
    simp only [Bool.and_eq_true,Bool.not_eq_true_eq_eq_false,decide_eq_true_eq,input.macro_eq,input.coordinate_eq,
      StoredRadialVertexScalar.scaled_eq]
    simpa only [and_assoc] using (P.isNearRadial_iff e).symm
  have hf : far.val=P.isFarPosRadial e := by
    apply Bool.eq_iff_iff.mpr
    change (!input.macroFlag e && decide (0 < input.coordinate (G.u e)) &&
      decide (0 < input.coordinate (G.v e)) && !near.val)=true ↔ _
    simp only [Bool.and_eq_true,Bool.not_eq_true_eq_eq_false,decide_eq_true_eq,input.macro_eq,input.coordinate_eq,hn]
    simp only [RadialParams.isFarPosRadial,decide_eq_true_eq,and_assoc]
  have hr : radial.val=P.isPivotRadial e := by
    apply Bool.eq_iff_iff.mpr
    change (!input.macroFlag e && ((vertices (G.u e)).pivot || (vertices (G.v e)).pivot))=true ↔ _
    simp only [Bool.and_eq_true,Bool.not_eq_true_eq_eq_false,Bool.or_eq_true,input.macro_eq,
      StoredRadialVertexScalar.pivot_eq]
    exact (P.isPivotRadial_iff e).symm
  exact
    { val :=
        { near := near.val
          near_eq := hn
          far := far.val
          far_eq := hf
          radial := radial.val
          radial_eq := hr }
      trace :=u.trace++v.trace++macroRead.trace++cu.trace++cv.trace++su.trace++sv.trace++pu.trace++pv.trace++
        positiveU.trace++positiveV.trace++uv.trace++vu.trace++near.trace++far.trace++radial.trace++List.replicate 3 .arrayWrite }

theorem readStoredRadialEdgeFlags_cost (input : StoredRadialCoordinateInput P)
    (vertices : ∀v,StoredRadialVertexScalar P v) (e : Fin G.m) :
    (readStoredRadialEdgeFlags P input vertices e).cost=29 := by
  unfold readStoredRadialEdgeFlags
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_singleton,List.length_replicate,
    Comp.realLt,Comp.realLe]

structure StoredRadialScalars where
  vertices : ∀v,StoredRadialVertexScalar P v
  edges : ∀e,StoredRadialEdgeFlags P e

noncomputable def buildStoredRadialScalars (input : StoredRadialCoordinateInput P) : Comp (StoredRadialScalars P) :=
  let vertices := buildDependentTable (readStoredRadialVertexScalar P input)
  let edges := buildDependentTable (readStoredRadialEdgeFlags P input vertices.val)
  {val:={vertices:=vertices.val,edges:=edges.val},trace:=vertices.trace++edges.trace}

theorem buildStoredRadialScalars_cost (input : StoredRadialCoordinateInput P) :
    (buildStoredRadialScalars P input).cost=G.n*(10*P.logK+8)+31*G.m := by
  unfold buildStoredRadialScalars
  simp only [Comp.cost,List.length_append]
  change (buildDependentTable (readStoredRadialVertexScalar P input)).cost+
    (buildDependentTable (readStoredRadialEdgeFlags P input _)).cost = _
  rw [buildDependentTable_cost,buildDependentTable_cost]
  simp_rw [readStoredRadialVertexScalar_cost,readStoredRadialEdgeFlags_cost,
    ← List.ofFn_eq_map,List.sum_ofFn]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

def radialTablesFromStoredScalars (input : StoredRadialCoordinateInput P) (scalars : StoredRadialScalars P)
    (native : Fin G.n → ℕ) (hnative : ∀v,native v=P.nativeShell v) : StoredRadialTables P where
  coordinate := input.coordinate
  coordinate_eq := input.coordinate_eq
  native := native
  native_eq := hnative
  scaled := fun v => (scalars.vertices v).scaled
  scaled_eq := fun v => (scalars.vertices v).scaled_eq
  pivot := fun v => (scalars.vertices v).pivot
  pivot_eq := fun v => (scalars.vertices v).pivot_eq
  macroFlag := input.macroFlag
  macro_eq := input.macro_eq
  nearFlag := fun e => (scalars.edges e).near
  near_eq := fun e => (scalars.edges e).near_eq
  farFlag := fun e => (scalars.edges e).far
  far_eq := fun e => (scalars.edges e).far_eq
  radialFlag := fun e => (scalars.edges e).radial
  radial_eq := fun e => (scalars.edges e).radial_eq

end SSSP.Local
