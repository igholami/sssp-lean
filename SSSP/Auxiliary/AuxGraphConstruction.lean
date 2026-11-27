import SSSP.Auxiliary.AuxEdgeRecords
import SSSP.Primitives.AdjacencyConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

structure AuxEdgeArray (data : AuxEdgeTables D cert) where
  edges : Array (AuxPackedEdge D)
  correct : edges.toList = (auxEdgeList D cert).map (auxPackedEdgeSpec D cert data)

noncomputable def buildAuxEdgeArray (data : AuxEdgeTables D cert) : Comp (AuxEdgeArray D cert data) := by
  let run := Comp.bind (Comp.emit .arrayWrite (#[] : Array (AuxPackedEdge D))) fun out =>
    scanAuxOriginalEdges D cert data (List.finRange G.m) out
  have hh : run.val.toList = (auxEdgeList D cert).map (auxPackedEdgeSpec D cert data) := by
    simp only [run,Comp.bind_val',Comp.emit_val,scanAuxOriginalEdges_val,Array.toList_empty,List.nil_append,auxEdgeList]
  exact {val := ⟨run.val, hh⟩, trace := run.trace}

theorem buildAuxEdgeArray_cost (data : AuxEdgeTables D cert) :
    (buildAuxEdgeArray D cert data).cost ≤ 1+35*G.m := by
  have h := scanAuxOriginalEdges_cost D cert data (List.finRange G.m) #[]
  change ((Comp.emit .arrayWrite (#[] : Array (AuxPackedEdge D))).bind
    (fun out => scanAuxOriginalEdges D cert data (List.finRange G.m) out)).cost ≤ _
  simpa only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_finRange] using Nat.add_le_add_left h 1


namespace AuxEdgeArray
variable {D cert} {data : AuxEdgeTables D cert} (store : AuxEdgeArray D cert data)
theorem size_eq : store.edges.size = (auxMultigraph D cert).m := by
  have h := congrArg List.length store.correct
  simpa only [Array.length_toList,List.length_map,auxMultigraph] using h

def get (i : Fin (auxMultigraph D cert).m) : AuxPackedEdge D :=
  store.edges[i.val]'(by rw [store.size_eq]; exact i.isLt)

theorem get_eq (i : Fin (auxMultigraph D cert).m) :
    store.get i = auxPackedEdgeSpec D cert data (auxOrigEdge D cert i) := by
  have h := congrArg (fun xs : List (AuxPackedEdge D) => xs[i.val]?) store.correct
  have hs : i.val < store.edges.size := by rw [store.size_eq]; exact i.isLt
  have hl : i.val < (auxEdgeList D cert).length := i.isLt
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem hs,List.getElem?_map,List.getElem?_eq_getElem hl] at h
  exact Option.some.inj h
end AuxEdgeArray

structure AuxGraphStorage (data : AuxEdgeTables D cert) where
  edgeArray : AuxEdgeArray D cert data
  incidence : Fin (auxN D) → List (Fin (auxMultigraph D cert).m)
  incidence_correct : ∀v, incidence v = (auxMultigraph D cert).adj v

noncomputable def buildAuxGraphStorage (data : AuxEdgeTables D cert) : Comp (AuxGraphStorage D cert data) := by
  let edges := buildAuxEdgeArray D cert data
  let src := fun i => (edges.val.get i).source
  let dst := fun i => (edges.val.get i).target
  let adj := buildIncidences src dst (List.finRange (auxMultigraph D cert).m)
  have hs : src = (auxMultigraph D cert).u := by
    funext i
    simp only [src,AuxEdgeArray.get_eq,auxPackedEdgeSpec,auxMultigraph]
  have ht : dst = (auxMultigraph D cert).v := by
    funext i
    simp only [dst,AuxEdgeArray.get_eq,auxPackedEdgeSpec,auxMultigraph]
  have ha : ∀v, adj.val v = (auxMultigraph D cert).adj v := by
    intro v
    simp only [adj,buildIncidences_val,hs,ht,auxMultigraph]
  exact {val := ⟨edges.val,adj.val,ha⟩,trace := edges.trace ++ adj.trace}

theorem buildAuxGraphStorage_cost (data : AuxEdgeTables D cert) :
    (buildAuxGraphStorage D cert data).cost ≤
      1+35*G.m + auxN D + 7*(auxMultigraph D cert).m := by
  have he := buildAuxEdgeArray_cost D cert data
  have ha := buildIncidences_cost
    (fun i => ((buildAuxEdgeArray D cert data).val.get i).source)
    (fun i => ((buildAuxEdgeArray D cert data).val.get i).target)
    (List.finRange (auxMultigraph D cert).m)
  simp only [List.length_finRange] at ha
  simp only [buildAuxGraphStorage,Comp.cost,List.length_append]
  change (buildAuxEdgeArray D cert data).cost +
    (buildIncidences _ _ _).cost ≤ _
  omega

namespace AuxGraphStorage
variable {D cert} {data : AuxEdgeTables D cert} (store : AuxGraphStorage D cert data)

def original (i : Fin (auxMultigraph D cert).m) : Fin G.m := (store.edgeArray.get i).original
def source (i : Fin (auxMultigraph D cert).m) : Fin (auxN D) := (store.edgeArray.get i).source
def target (i : Fin (auxMultigraph D cert).m) : Fin (auxN D) := (store.edgeArray.get i).target
def weight (i : Fin (auxMultigraph D cert).m) : ℝ := (store.edgeArray.get i).weight
def tree (i : Fin (auxMultigraph D cert).m) : Bool := (store.edgeArray.get i).tree

theorem original_eq (i : Fin (auxMultigraph D cert).m) : store.original i = auxOrigEdge D cert i := by
  simp only [original,AuxEdgeArray.get_eq,auxPackedEdgeSpec]
theorem source_eq (i : Fin (auxMultigraph D cert).m) : store.source i = (auxMultigraph D cert).u i := by
  simp only [source,AuxEdgeArray.get_eq,auxPackedEdgeSpec,auxMultigraph]
theorem target_eq (i : Fin (auxMultigraph D cert).m) : store.target i = (auxMultigraph D cert).v i := by
  simp only [target,AuxEdgeArray.get_eq,auxPackedEdgeSpec,auxMultigraph]
theorem weight_eq (i : Fin (auxMultigraph D cert).m) : store.weight i = (auxMultigraph D cert).w i := by
  simp only [weight,AuxEdgeArray.get_eq,auxPackedEdgeSpec,auxMultigraph]
theorem tree_correct (i : Fin (auxMultigraph D cert).m) : store.tree i = true ↔ i ∈ auxTreeEdgeSet D cert := by
  simp only [tree,AuxEdgeArray.get_eq,auxPackedEdgeSpec,data.forest_correct,auxTreeEdgeSet,
    Finset.mem_filter,Finset.mem_univ,true_and]
end AuxGraphStorage
end SSSP.Auxiliary
