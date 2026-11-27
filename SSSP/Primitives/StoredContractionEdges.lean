import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.EulerTourConstruction

/-! A single endpoint scan copies precisely the crossing edges, including
original edge IDs and actual stored weights, into a dense ordered array. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure StoredContractionEdge (k m o : ℕ) where
  localEdge : Fin m
  original : Fin o
  source : Fin k
  target : Fin k
  weight : ℝ

 def contractionEdgeSpec {n m k o : ℕ} (src dst : Fin m→Fin n) (weight : Fin m→ℝ)
    (original : Fin m→Fin o) (part : Fin n→Fin k) (e : Fin m) : StoredContractionEdge k m o :=
  ⟨e,original e,part (src e),part (dst e),weight e⟩

 def readContractionEdges {n m k o : ℕ} (src dst : Fin m→Fin n) (weight : Fin m→ℝ)
    (original : Fin m→Fin o) (part : Fin n→Fin k) :
    List (Fin m)→Comp (List (StoredContractionEdge k m o))
  | [] =>Comp.pure []
  | e::rest =>
    Comp.bind (Comp.emit .arrayRead e) fun edge =>
    Comp.bind (Comp.emit .arrayRead (src edge)) fun u =>
    Comp.bind (Comp.emit .arrayRead (dst edge)) fun v =>
    Comp.bind (Comp.emit .arrayRead (part u)) fun a =>
    Comp.bind (Comp.emit .arrayRead (part v)) fun b =>
    Comp.bind (Comp.emit .wordCmp (decide (a≠b))) fun crossing =>
      if crossing then
        Comp.bind (Comp.emit .arrayRead (original edge)) fun origin =>
        Comp.bind (Comp.emit .arrayRead (weight edge)) fun value =>
        Comp.bind (Comp.emit .realCopy value) fun copied =>
        Comp.bind (readContractionEdges src dst weight original part rest) fun tail =>
          Comp.emitN .arrayWrite 6 (⟨edge,origin,a,b,copied⟩::tail)
      else readContractionEdges src dst weight original part rest

 theorem readContractionEdges_val {n m k o : ℕ} (src dst : Fin m→Fin n) (weight : Fin m→ℝ)
    (original : Fin m→Fin o) (part : Fin n→Fin k) (edges : List (Fin m)) :
    (readContractionEdges src dst weight original part edges).val=
      (edges.filter fun e=>decide (part (src e)≠part (dst e))).map (contractionEdgeSpec src dst weight original part) :=by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
    simp only [readContractionEdges,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.filter_cons,List.map_cons,contractionEdgeSpec,ih]
    split_ifs <;>simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,List.map_cons,contractionEdgeSpec]

 theorem readContractionEdges_cost {n m k o : ℕ} (src dst : Fin m→Fin n) (weight : Fin m→ℝ)
    (original : Fin m→Fin o) (part : Fin n→Fin k) (edges : List (Fin m)) :
    (readContractionEdges src dst weight original part edges).cost≤15*edges.length :=by
  induction edges with
  | nil=>simp [readContractionEdges]
  | cons e rest ih=>
    simp only [readContractionEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    split_ifs <;> (try simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost]) <;>omega

structure StoredContractionTable {n m k o : ℕ} (src dst : Fin m→Fin n) (weight : Fin m→ℝ)
    (original : Fin m→Fin o) (part : Fin n→Fin k) (edges : List (Fin m)) where
  rows : Array (StoredContractionEdge k m o)
  correct : rows.toList=(edges.filter fun e=>decide (part (src e)≠part (dst e))).map
    (contractionEdgeSpec src dst weight original part)

noncomputable def buildStoredContractionTable {n m k o : ℕ} (src dst : Fin m→Fin n) (weight : Fin m→ℝ)
    (original : Fin m→Fin o) (part : Fin n→Fin k) (edges : List (Fin m)) :
    Comp (StoredContractionTable src dst weight original part edges) :=by
  let read:=readContractionEdges src dst weight original part edges
  let array:=copyWordListToArray read.val #[]
  have correct : array.val.toList=(edges.filter fun e=>decide (part (src e)≠part (dst e))).map
      (contractionEdgeSpec src dst weight original part) :=by
    rw [copyWordListToArray_val,Array.toList_empty,List.nil_append,readContractionEdges_val]
  exact ⟨⟨array.val,correct⟩,read.trace++array.trace⟩

 theorem buildStoredContractionTable_cost {n m k o : ℕ} (src dst : Fin m→Fin n) (weight : Fin m→ℝ)
    (original : Fin m→Fin o) (part : Fin n→Fin k) (edges : List (Fin m)) :
    (buildStoredContractionTable src dst weight original part edges).cost≤17*edges.length :=by
  have hr:=readContractionEdges_cost src dst weight original part edges
  have hl : (readContractionEdges src dst weight original part edges).val.length≤edges.length :=by
    rw [readContractionEdges_val,List.length_map]
    exact List.length_filter_le _ _
  unfold buildStoredContractionTable
  simp only [Comp.cost,List.length_append]
  change (readContractionEdges src dst weight original part edges).cost+(copyWordListToArray _ _).cost≤_
  rw [copyWordListToArray_cost]
  omega

namespace StoredContractionTable
variable {n m k o : ℕ} {src dst : Fin m→Fin n} {weight : Fin m→ℝ}
    {original : Fin m→Fin o} {part : Fin n→Fin k} {edges : List (Fin m)}
    (table : StoredContractionTable src dst weight original part edges)

 theorem size_le : table.rows.size≤edges.length :=by
  have h:=congrArg List.length table.correct
  simp only [Array.length_toList,List.length_map] at h
  exact h.le.trans (List.length_filter_le _ _)

 theorem local_ids : table.rows.toList.map StoredContractionEdge.localEdge=
    edges.filter (fun e=>decide (part (src e)≠part (dst e))) :=by
  rw [table.correct,List.map_map]
  simp [Function.comp_def,contractionEdgeSpec]

 theorem entry_eq (e : Fin table.rows.size) :
    table.rows[e.val]=contractionEdgeSpec src dst weight original part table.rows[e.val].localEdge :=by
  have member : table.rows[e.val]∈table.rows.toList :=Array.getElem_mem_toList e.isLt
  rw [table.correct] at member
  obtain ⟨edge,_,equal⟩:=List.mem_map.mp member
  rw [←equal]
  rfl

 theorem local_injective (nodup : edges.Nodup) :
    Function.Injective (fun e : Fin table.rows.size=>table.rows[e.val].localEdge) :=by
  have hn : (table.rows.toList.map StoredContractionEdge.localEdge).Nodup :=by
    rw [table.local_ids]
    exact nodup.filter _
  intro a b equal
  apply Fin.ext
  have h : (table.rows.toList.map StoredContractionEdge.localEdge)[a.val]'(by simpa using a.isLt)=
      (table.rows.toList.map StoredContractionEdge.localEdge)[b.val]'(by simpa using b.isLt) :=by
    simpa only [List.getElem_map,Array.getElem_toList] using equal
  exact hn.getElem_inj_iff.mp h

 theorem complete (e : Fin m) (member : e∈edges) (crossing : part (src e)≠part (dst e)) :
    ∃i : Fin table.rows.size,table.rows[i.val].localEdge=e :=by
  have hm : contractionEdgeSpec src dst weight original part e∈table.rows.toList :=by
    rw [table.correct]
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨member,decide_eq_true crossing⟩,rfl⟩
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem hm
  refine ⟨⟨i,by simpa only [Array.length_toList] using hi⟩,?_⟩
  have h:=congrArg StoredContractionEdge.localEdge he
  simpa only [Array.getElem_toList,contractionEdgeSpec] using h
end StoredContractionTable

 theorem incidenceList_total_le {n m : ℕ} (src dst : Fin m→Fin n) (edges : List (Fin m)) :
    (∑v : Fin n,(edges.filter fun e=>decide (src e=v ∨dst e=v)).length)≤2*edges.length :=by
  induction edges with
  | nil=>simp
  | cons e es ih=>
    have hf : (fun v : Fin n=>((e::es).filter fun j=>decide (src j=v ∨dst j=v)).length)=
        (fun v=>(if src e=v ∨dst e=v then 1 else 0)+(es.filter fun j=>decide (src j=v ∨dst j=v)).length) :=by
      funext v
      by_cases h : src e=v ∨dst e=v <;>simp [List.filter_cons,h,Nat.add_comm]
    rw [hf,Finset.sum_add_distrib]
    have he : (∑v : Fin n,if src e=v ∨dst e=v then 1 else 0)≤2 :=by
      calc _≤∑v : Fin n,((if src e=v then 1 else 0)+(if dst e=v then 1 else 0)) :=by
              apply Finset.sum_le_sum
              intro v _
              split_ifs <;>omega
           _=2 :=by rw [Finset.sum_add_distrib];simp
    simp only [List.length_cons]
    omega

end SSSP.Primitives
