import SSSP.Outer.StoredPrunedPosGraph
import SSSP.Local.StoredRadialTableConstruction
import SSSP.Local.PreparedRuntimeRadialGraph
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert} (data : StoredPrunedIncidences D cert tables)
  (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v)

/-- Parameters point to the computed coordinate, macro-flag and physical graph
arrays. Semantic outer parameters occur only in the representation proof. -/
noncomputable def storedOuterRadialParams : RadialParams (data.posGraph hmst) where
  coord:=coordinate
  coord_nonneg:=fun v=>Eq.mpr (congrArg (fun w : ℝ=>0≤w) (hc v)) (J_nonneg D cert v)
  pivots:=D.A
  coord_eq_zero_iff:=by
    intro v
    constructor
    · intro h
      exact (J_eq_zero_iff_mem_A D cert hmst v).mp ((hc v).symm.trans h)
    · intro h
      exact (hc v).trans ((J_eq_zero_iff_mem_A D cert hmst v).mpr h)
  logK:=4
  logK_pos:=by norm_num
  isMacro:=fun e=>data.records[e.val].macroFlag
  no_pivot_radial:=by
    intro e hm
    let j : Fin data.records.size:=⟨e.val,e.isLt⟩
    let i:=Fin.cast data.edge_size j
    have hcan : (storedOuterEdgeSpec D cert tables (outerPrunedOrigEdge D cert i)).macroFlag=false→
        ¬((storedOuterEdgeSpec D cert tables (outerPrunedOrigEdge D cert i)).source∈D.A ∧
          (storedOuterEdgeSpec D cert tables (outerPrunedOrigEdge D cert i)).target∈D.A) :=
      (outerRadialParams D cert hmst).no_pivot_radial i
    have hrow:=Eq.mpr (congrArg (fun row : StoredOuterEdge G.n G.m cert.dict.length=>
      row.macroFlag=false→¬(row.source∈D.A ∧ row.target∈D.A)) (data.record_at j)) hcan
    exact hrow hm

private theorem finBoolFunction_heq {left right : ℕ} (h : left=right)
    (f : Fin left→Bool) (g : Fin right→Bool) (he : ∀i,f i=g (Fin.cast h i)) : HEq f g := by
  cases h
  exact heq_of_eq (funext he)

private theorem radialParams_heq_of_arrays {A B : PosGraph} (hG : A=B)
    (P : RadialParams A) (Q : RadialParams B)
    (hc : HEq P.coord Q.coord) (hp : HEq P.pivots Q.pivots)
    (hk : P.logK=Q.logK) (hm : HEq P.isMacro Q.isMacro) : HEq P Q := by
  cases hG
  cases P
  cases Q
  cases hc
  cases hp
  cases hk
  cases hm
  rfl

 theorem storedOuterRadialParams_canonical :
    (⟨data.posGraph hmst,storedOuterRadialParams (hmst:=hmst) data coordinate hc⟩ : ΣH : PosGraph,RadialParams H)=
      ⟨outerPrunedGraph D cert hmst,outerRadialParams D cert hmst⟩ := by
  have hg:=data.canonical_posGraph hmst
  have hcoord : HEq (storedOuterRadialParams (hmst:=hmst) data coordinate hc).coord (outerRadialParams D cert hmst).coord := by
    change HEq coordinate (fun v=>J D cert v)
    exact heq_of_eq (funext hc)
  have hpivots : HEq (storedOuterRadialParams (hmst:=hmst) data coordinate hc).pivots (outerRadialParams D cert hmst).pivots := HEq.rfl
  have hmacro : HEq (storedOuterRadialParams (hmst:=hmst) data coordinate hc).isMacro (outerRadialParams D cert hmst).isMacro := by
    apply finBoolFunction_heq data.edge_size
    intro i
    exact congrArg StoredOuterEdge.macroFlag (data.record_at i)
  have hparams:=radialParams_heq_of_arrays hg (storedOuterRadialParams (hmst:=hmst) data coordinate hc)
    (outerRadialParams D cert hmst) hcoord hpivots rfl hmacro
  exact Sigma.ext hg hparams

/-- Proof-erased transport preserves every returned array while changing its
index type to the canonical outer parameter type used by existing theorems. -/
noncomputable def transportStoredOuterPreparation
    (input : PreparedRuntimeRadialGraph (storedOuterRadialParams (hmst:=hmst) data coordinate hc)) :
    PreparedRuntimeRadialGraph (outerRadialParams D cert hmst) :=
  Eq.mp (congrArg (fun pair : ΣH : PosGraph,RadialParams H=>PreparedRuntimeRadialGraph pair.2)
    (storedOuterRadialParams_canonical (hmst:=hmst) data coordinate hc)) input

noncomputable def prepareStoredOuterOrdinaryGraph : Comp (PreparedRuntimeRadialGraph (outerRadialParams D cert hmst)) :=
  let P:=storedOuterRadialParams (hmst:=hmst) data coordinate hc
  let input : StoredRadialCoordinateInput P := {
    coordinate:=coordinate
    coordinate_eq:=fun _=>rfl
    macroFlag:=P.isMacro
    macro_eq:=fun _=>rfl }
  let scalar:=buildStoredRadialTables P input
  let prepared:=prepareRuntimeRadialGraph P scalar.val
  {val:=transportStoredOuterPreparation data coordinate hc prepared.val,trace:=scalar.trace++prepared.trace}

 theorem prepareStoredOuterOrdinaryGraph_cost :
    (prepareStoredOuterOrdinaryGraph (hmst:=hmst) data coordinate hc).cost=
      let P:=storedOuterRadialParams (hmst:=hmst) data coordinate hc
      let input : StoredRadialCoordinateInput P := {
        coordinate:=coordinate
        coordinate_eq:=fun _=>rfl
        macroFlag:=P.isMacro
        macro_eq:=fun _=>rfl }
      (buildStoredRadialTables P input).cost+
        (prepareRuntimeRadialGraph P (buildStoredRadialTables P input).val).cost := by
  simp only [prepareStoredOuterOrdinaryGraph,Comp.cost,List.length_append]
end SSSP.Outer
