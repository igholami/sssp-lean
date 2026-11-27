import SSSP.Outer.StoredAugmentedOrdinaryArcs
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)
  (edges : StoredPrunedIncidences D cert tables)

 theorem copyStoredAugmentedOrdinaryArcs_val
    (records : List {r : RadialArcRecord (outerRadialParams D cert hmst) //
      (outerRadialParams D cert hmst).HasArc r.1 r.2.1 r.2.2}) :
    (copyStoredAugmentedOrdinaryArcs data edges records).val=records.map (fun r=>
      (readStoredAugmentedOrdinaryArc data edges r.val r.property).val) := by
  induction records with
  | nil=>rfl
  | cons r rest ih=>simp only [copyStoredAugmentedOrdinaryArcs,Comp.bind_val',Comp.emit_val,List.map_cons,ih]

 theorem buildStoredAugmentedOrdinaryArcs_length
    (records : List (RadialArcRecord (outerRadialParams D cert hmst)))
    (hc : ∀x y kind,(x,y,kind)∈records ↔ (outerRadialParams D cert hmst).HasArc x y kind) :
    (buildStoredAugmentedOrdinaryArcs data edges records hc).val.length=records.length := by
  simp only [buildStoredAugmentedOrdinaryArcs,copyStoredAugmentedOrdinaryArcs_val,List.length_map,List.length_attach]

 theorem storedOrdinaryArcs_complete
    (records : List (RadialArcRecord (outerRadialParams D cert hmst)))
    (hc : ∀x y kind,(x,y,kind)∈records ↔ (outerRadialParams D cert hmst).HasArc x y kind)
    (x y : AugState D cert hmst) (kind : ArcKind (outerPrunedGraph D cert hmst).m)
    (h : AugHasArc D cert hmst x y (.ord kind)) :
    ∃arc∈(buildStoredAugmentedOrdinaryArcs data edges records hc).val,
      StoredAugmentedArc.matches data arc x y (.ord kind) := by
  obtain ⟨ox,oy,hx,hy,ha⟩:=h
  let record : RadialArcRecord (outerRadialParams D cert hmst):=(ox,oy,kind)
  let arc:=(readStoredAugmentedOrdinaryArc data edges record ha).val
  have hm : record∈records:=(hc ox oy kind).mpr ha
  have hmem : arc∈(buildStoredAugmentedOrdinaryArcs data edges records hc).val := by
    rw [buildStoredAugmentedOrdinaryArcs,copyStoredAugmentedOrdinaryArcs_val,List.map_map]
    apply List.mem_map.mpr
    exact ⟨⟨record,hm⟩,List.mem_attach _ _,rfl⟩
  have hs : arc.source=data.index (.ord ox):=(data.readOrdinary ox.val.1 ox.val.2 ox.property).val.property
  have ht : arc.target=data.index (.ord oy):=(data.readOrdinary oy.val.1 oy.val.2 oy.property).val.property
  exact ⟨arc,hmem,hs.trans (congrArg data.index hx).symm,ht.trans (congrArg data.index hy).symm,rfl⟩
end SSSP.Outer
