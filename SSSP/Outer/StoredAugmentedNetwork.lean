import SSSP.Outer.StoredAugmentedArcLengths
import SSSP.Primitives.BucketConstruction
import SSSP.Primitives.EulerTourConstruction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

noncomputable def appendStoredAugmentedArcs : List (StoredAugmentedArc data)→List (StoredAugmentedArc data)→Comp (List (StoredAugmentedArc data))
  | [],tail=>Comp.pure tail
  | a::rest,tail=>Comp.bind (Comp.emit .arrayRead a) fun a=>
      Comp.bind (appendStoredAugmentedArcs rest tail) fun rest=>Comp.emit .arrayWrite (a::rest)

@[simp] theorem appendStoredAugmentedArcs_val (front tail : List (StoredAugmentedArc data)) :
    (appendStoredAugmentedArcs data front tail).val=front++tail := by
  induction front with
  | nil=>rfl
  | cons a rest ih=>simp only [appendStoredAugmentedArcs,Comp.bind_val',Comp.emit_val,List.cons_append,ih]

@[simp] theorem appendStoredAugmentedArcs_cost (front tail : List (StoredAugmentedArc data)) :
    (appendStoredAugmentedArcs data front tail).cost=2*front.length := by
  induction front with
  | nil=>rfl
  | cons a rest ih=>simp only [appendStoredAugmentedArcs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons];omega

/-- The actual augmented arc array and its outgoing incidence lists. Physical
projection/state-graph packaging are separate later stages. -/
structure StoredAugmentedNetwork where
  arcs : Array (StoredAugmentedArc data)
  outgoing : Fin data.size→List (Fin arcs.size)
  outgoing_eq : ∀v,outgoing v=(List.finRange arcs.size).filter (fun e=>decide (arcs[e.val].source=v))
  complete : ∀x y kind,AugHasArc D cert hmst x y kind→
    ∃e : Fin arcs.size,StoredAugmentedArc.matches data arcs[e.val] x y kind

noncomputable def buildStoredAugmentedNetwork (edges : StoredPrunedIncidences D cert tables)
    (tree : StoredOwnerTreeData D) (index : StoredPrunedEdgeIndex D cert)
    (records : List (RadialArcRecord (outerRadialParams D cert hmst)))
    (hc : ∀x y kind,(x,y,kind)∈records ↔ (outerRadialParams D cert hmst).HasArc x y kind) :
    Comp (StoredAugmentedNetwork data) := by
  let ord:=buildStoredAugmentedOrdinaryArcs data edges records hc
  let enter:=buildStoredAugmentedEnterArcs data tables
  let exit:=buildStoredAugmentedExitArcs data
  let steps:=buildStoredAugmentedTreeArcs data tables tree index
  let tail:=appendStoredAugmentedArcs data exit.val steps.val
  let middle:=appendStoredAugmentedArcs data enter.val tail.val
  let all:=appendStoredAugmentedArcs data ord.val middle.val
  let array:=copyWordListToArray all.val #[]
  let buckets:=buildBuckets (fun e : Fin array.val.size=>array.val[e.val].source) id (List.finRange array.val.size)
  have hlist : array.val.toList=ord.val++enter.val++exit.val++steps.val := by
    simp only [array,copyWordListToArray_val,Array.toList_empty,List.nil_append,all,middle,tail,
      appendStoredAugmentedArcs_val,List.append_assoc]
  have complete : ∀x y kind,AugHasArc D cert hmst x y kind→
      ∃e : Fin array.val.size,StoredAugmentedArc.matches data array.val[e.val] x y kind := by
    intro x y kind ha
    have hm : ∃arc∈array.val.toList,StoredAugmentedArc.matches data arc x y kind := by
      rw [hlist]
      simp only [List.mem_append]
      cases kind with
      | ord k=>
        obtain ⟨arc,hm,hs⟩:=storedOrdinaryArcs_complete data edges records hc x y k ha
        exact ⟨arc,Or.inl (Or.inl (Or.inl hm)),hs⟩
      | enterTreeIn=>
        obtain ⟨arc,hm,hs⟩:=storedEnterArcs_complete data tables x y ha
        exact ⟨arc,Or.inl (Or.inl (Or.inr hm)),hs⟩
      | exitTreeOut=>
        obtain ⟨arc,hm,hs⟩:=storedExitArcs_complete data x y ha
        exact ⟨arc,Or.inl (Or.inr hm),hs⟩
      | treeInStep e=>
        obtain ⟨arc,hm,hs⟩:=storedTreeInArcs_complete data tables tree index x y e ha
        exact ⟨arc,Or.inr hm,hs⟩
      | treeOutStep e=>
        obtain ⟨arc,hm,hs⟩:=storedTreeOutArcs_complete data tables tree index x y e ha
        exact ⟨arc,Or.inr hm,hs⟩
    obtain ⟨arc,hm,hs⟩:=hm
    obtain ⟨i,hi,hget⟩:=List.getElem_of_mem hm
    have hi' : i<array.val.size:=by simpa only [Array.length_toList] using hi
    have hentry : array.val[i]'hi'=arc:=by simpa only [Array.getElem_toList] using hget
    exact ⟨⟨i,hi'⟩,hentry.symm ▸ hs⟩
  have adjEq : ∀v,buckets.val v=(List.finRange array.val.size).filter (fun e=>decide (array.val[e.val].source=v)) := by
    intro v
    simpa only [List.map_id] using buildBuckets_val (fun e : Fin array.val.size=>array.val[e.val].source) id (List.finRange array.val.size) v
  exact {
    val:=⟨array.val,buckets.val,adjEq,complete⟩
    trace:=ord.trace++enter.trace++exit.trace++steps.trace++tail.trace++middle.trace++all.trace++array.trace++buckets.trace}
end SSSP.Outer
