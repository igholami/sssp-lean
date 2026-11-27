import SSSP.Outer.StoredNumericAlignment
import SSSP.Outer.OuterGridConstructionCost

/-! Actual support merging, named ranges and cutoff arrays addressed by the
returned augmented block IDs. No canonical block lookup is executed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}

structure StoredNumericSupport (alignment : StoredNumericAlignment columns base) where
  support : OuterSupportGrid D cert alignment.alignment.aligned alignment.entry
    (outerScaleOf columns.scale) prep.edges.nameMinimum
  ranges : ∀idx,{range : Option (ℕ×ℕ) // OuterRangeSpec D cert support.grid support.lo prep.edges.nameMinimum idx range}
  cutoffs : ∀B,{cutoff : ℝ // OuterCutoffSpec support.grid alignment.alignment.aligned
    (outerScaleOf columns.scale) B cutoff}

noncomputable def buildStoredNumericSupport (alignment : StoredNumericAlignment columns base) :
    Comp (StoredNumericSupport alignment) :=
  Comp.bind (buildOuterSupportGrid D cert alignment.alignment.aligned alignment.entry
    (outerScaleOf columns.scale) prep.edges.nameMinimum alignment.supportInputs) fun support =>
  Comp.bind (buildOuterNameRanges D cert alignment.supportInputs support) fun ranges =>
  Comp.bind (buildOuterCutoffs D cert alignment.supportInputs support ranges) fun cutoffs =>
    Comp.pure ⟨support,ranges,cutoffs⟩

noncomputable def numericSupportWork (nb : ℕ) : ℕ :=
  let len := D.cutEdges.card+cert.dict.length
  10*nb+(6+3*outerFExp D cert)*cert.dict.length+5*G.m+
    (3*Nat.clog 2 (len+2)*len+(15+25*outerFExp D cert)*len)+
    cert.dict.length*(3*outerFExp D cert+10*(Nat.clog 2 ((5*outerFExp D cert+1)*len+2)+1)+7)+
    nb*(5*Nat.clog 2 (5*outerFExp D cert+3)+13)

 theorem buildStoredNumericSupport_cost (alignment : StoredNumericAlignment columns base) :
    (buildStoredNumericSupport alignment).cost≤100*numericSupportWork (D:=D) (cert:=cert) stars.blocks.size := by
  let support := buildOuterSupportGrid D cert alignment.alignment.aligned alignment.entry
    (outerScaleOf columns.scale) prep.edges.nameMinimum alignment.supportInputs
  let ranges := buildOuterNameRanges D cert alignment.supportInputs support.val
  have hs := buildOuterSupportGrid_cost D cert alignment.alignment.aligned alignment.entry
    (outerScaleOf columns.scale) prep.edges.nameMinimum alignment.supportInputs
  have hr := buildOuterNameRanges_cost_uniform D cert alignment.supportInputs support.val
  have hc := buildOuterCutoffs_cost_coarse D cert alignment.supportInputs support.val ranges.val
  unfold buildStoredNumericSupport
  simp only [Comp.bind_cost',Comp.pure_cost,Nat.add_zero]
  change support.cost+(ranges.cost+(buildOuterCutoffs D cert alignment.supportInputs support.val ranges.val).cost)≤_
  change support.cost≤_ at hs
  change ranges.cost≤_ at hr
  unfold numericSupportWork
  dsimp only
  omega

structure StoredNumericGridPreparation (columns : StoredNumericGridTables prep stars)
    (base : StoredNumericBaseWitnesses prep stars) where
  alignment : StoredNumericAlignment columns base
  result : StoredNumericSupport alignment

noncomputable def buildStoredNumericGridPreparation (columns : StoredNumericGridTables prep stars)
    (base : StoredNumericBaseWitnesses prep stars) : Comp (StoredNumericGridPreparation columns base) :=
  Comp.bind (buildStoredNumericAlignment columns base) fun alignment =>
    Comp.map (fun result => ⟨alignment,result⟩) (buildStoredNumericSupport alignment)

 theorem buildStoredNumericGridPreparation_cost (columns : StoredNumericGridTables prep stars)
    (base : StoredNumericBaseWitnesses prep stars) :
    (buildStoredNumericGridPreparation columns base).cost≤
      100*(1142*stars.blocks.size+cert.dict.length*((Nat.log 2 stars.blocks.size+1)*(2*outerFExp D cert+1)+9)+
      numericSupportWork (D:=D) (cert:=cert) stars.blocks.size) := by
  have ha := buildStoredNumericAlignment_cost columns base
  have hs := buildStoredNumericSupport_cost (buildStoredNumericAlignment columns base).val
  rw [buildStoredNumericGridPreparation,Comp.bind_cost']
  change (buildStoredNumericAlignment columns base).cost+
    (buildStoredNumericSupport (buildStoredNumericAlignment columns base).val).cost≤_
  omega
end SSSP.Outer
