import SSSP.Outer.StoredPrunedEdgeReads
import SSSP.Outer.StoredAugmentedSpecialCompleteness
import SSSP.Local.LocalMacroFreeGraph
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

noncomputable def readStoredOuterArcLength (kind : ArcKind (outerPrunedGraph D cert hmst).m) :
    Comp {w : ℝ //w=(outerRadialParams D cert hmst).arcLen kind} := by
  let branch:=Comp.emit .branch kind
  let run : Comp {w : ℝ //w=(outerRadialParams D cert hmst).arcLen branch.val}:=
    match branch.val with
    | .phaseSwitch=>Comp.emit .realZero ⟨0,rfl⟩
    | .intrastate e=>edges.readWeight e
    | .nearTransfer e=>edges.readWeight e
    | .farTransfer e=>edges.readWeight e
    | .pivotRadial e=>edges.readWeight e
    | .macroReset e=>edges.readWeight e
  exact {val:=run.val,trace:=branch.trace++run.trace}

 theorem readStoredOuterArcLength_cost (kind : ArcKind (outerPrunedGraph D cert hmst).m) :
    (readStoredOuterArcLength edges kind).cost≤3 := by
  cases kind <;> simp only [readStoredOuterArcLength,Comp.cost,List.length_append]
  all_goals first
    | (change 2≤3; omega)
    | (change 1+(edges.readWeight _).cost≤3; erw [StoredPrunedIncidences.readWeight_cost])

noncomputable def readStoredAugmentedOrdinaryArc
    (record : RadialArcRecord (outerRadialParams D cert hmst))
    (hvalid : (outerRadialParams D cert hmst).HasArc record.1 record.2.1 record.2.2) :
    Comp (StoredAugmentedArc data) := by
  let fields:=Comp.emitN .arrayRead 3 record
  let source:=data.readOrdinary fields.val.1.val.1 fields.val.1.val.2 fields.val.1.property
  let target:=data.readOrdinary fields.val.2.1.val.1 fields.val.2.1.val.2 fields.val.2.1.property
  let length:=readStoredOuterArcLength edges fields.val.2.2
  let arc : StoredAugmentedArc data:={
    source:=source.val.val
    target:=target.val.val
    kind:=.ord fields.val.2.2
    length:=length.val.val
    valid:=by
      rw [source.val.property,target.val.property,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact ⟨record.1,record.2.1,rfl,rfl,hvalid⟩
    length_eq:=length.val.property }
  let out:=Comp.emitN .arrayWrite 4 arc
  exact {val:=out.val,trace:=fields.trace++source.trace++target.trace++length.trace++out.trace}

 theorem readStoredAugmentedOrdinaryArc_cost
    (record : RadialArcRecord (outerRadialParams D cert hmst))
    (hvalid : (outerRadialParams D cert hmst).HasArc record.1 record.2.1 record.2.2) :
    (readStoredAugmentedOrdinaryArc data edges record hvalid).cost≤20 := by
  have hs:=data.readOrdinary_cost record.1.val.1 record.1.val.2 record.1.property
  have ht:=data.readOrdinary_cost record.2.1.val.1 record.2.1.val.2 record.2.1.property
  have hl:=readStoredOuterArcLength_cost edges record.2.2
  simp only [readStoredAugmentedOrdinaryArc,Comp.cost,List.length_append]
  change 3+(data.readOrdinary record.1.val.1 record.1.val.2 record.1.property).cost+
    (data.readOrdinary record.2.1.val.1 record.2.1.val.2 record.2.1.property).cost+
    (readStoredOuterArcLength edges record.2.2).cost+4≤20
  omega

noncomputable def copyStoredAugmentedOrdinaryArcs :
    List {r : RadialArcRecord (outerRadialParams D cert hmst) //
      (outerRadialParams D cert hmst).HasArc r.1 r.2.1 r.2.2}→Comp (List (StoredAugmentedArc data))
  | []=>Comp.pure []
  | r::rest=>Comp.bind (readStoredAugmentedOrdinaryArc data edges r.val r.property) fun arc=>
      Comp.bind (copyStoredAugmentedOrdinaryArcs rest) fun tail=>Comp.emit .arrayWrite (arc::tail)

 theorem copyStoredAugmentedOrdinaryArcs_cost
    (records : List {r : RadialArcRecord (outerRadialParams D cert hmst) //
      (outerRadialParams D cert hmst).HasArc r.1 r.2.1 r.2.2}) :
    (copyStoredAugmentedOrdinaryArcs data edges records).cost≤21*records.length := by
  induction records with
  | nil=>rfl
  | cons r rest ih=>
    have hc:=readStoredAugmentedOrdinaryArc_cost data edges r.val r.property
    simp only [copyStoredAugmentedOrdinaryArcs,Comp.bind_cost',Comp.emit_cost,List.length_cons]
    omega

noncomputable def buildStoredAugmentedOrdinaryArcs
    (records : List (RadialArcRecord (outerRadialParams D cert hmst)))
    (hc : ∀x y kind,(x,y,kind)∈records ↔ (outerRadialParams D cert hmst).HasArc x y kind) :
    Comp (List (StoredAugmentedArc data)) :=
  copyStoredAugmentedOrdinaryArcs data edges (records.attach.map fun r=>
    ⟨r.val,(hc r.val.1 r.val.2.1 r.val.2.2).mp r.property⟩)

 theorem buildStoredAugmentedOrdinaryArcs_cost
    (records : List (RadialArcRecord (outerRadialParams D cert hmst)))
    (hc : ∀x y kind,(x,y,kind)∈records ↔ (outerRadialParams D cert hmst).HasArc x y kind) :
    (buildStoredAugmentedOrdinaryArcs data edges records hc).cost≤21*records.length := by
  simpa only [buildStoredAugmentedOrdinaryArcs,List.length_map,List.length_attach] using
    copyStoredAugmentedOrdinaryArcs_cost data edges (records.attach.map fun r=>
      ⟨r.val,(hc r.val.1 r.val.2.1 r.val.2.2).mp r.property⟩)
end SSSP.Outer
