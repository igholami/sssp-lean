import SSSP.Local.RuntimeTreeBlockGraph

/-! Copy retained original edge IDs and their three physical fields into arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable (G : Multigraph)

def physicalEdgeRow (e : Fin G.m) : StoredRuntimeTreeEdge G.n :=
  ⟨G.u e,G.v e,G.w e,G.w_nonneg e⟩

def copyPhysicalEdgeRows : List (Fin G.m) →
    (Array (Fin G.m) × Array (StoredRuntimeTreeEdge G.n)) →
    Comp (Array (Fin G.m) × Array (StoredRuntimeTreeEdge G.n))
  | [],out => Comp.pure out
  | e::rest,out =>
    let id := Comp.emit .arrayRead e
    let fields := Comp.emitN .arrayRead 3 (G.u id.val,G.v id.val,G.w id.val)
    let row : StoredRuntimeTreeEdge G.n := ⟨fields.val.1,fields.val.2.1,fields.val.2.2,G.w_nonneg id.val⟩
    let write : Comp (Array (Fin G.m) × Array (StoredRuntimeTreeEdge G.n)) :=
      {val:=(out.1.push id.val,out.2.push row),trace:=[.wordAdd,.wordAdd]++List.replicate 6 .arrayWrite}
    let tail := copyPhysicalEdgeRows rest write.val
    {val:=tail.val,trace:=id.trace++fields.trace++write.trace++tail.trace}

theorem copyPhysicalEdgeRows_val (edges : List (Fin G.m)) (out) :
    (copyPhysicalEdgeRows G edges out).val.1.toList=out.1.toList++edges ∧
      (copyPhysicalEdgeRows G edges out).val.2.toList=out.2.toList++edges.map (physicalEdgeRow G) := by
  induction edges generalizing out with
  | nil => simp [copyPhysicalEdgeRows]
  | cons e rest ih =>
    simp only [copyPhysicalEdgeRows,Comp.emit_val,Comp.emitN_val]
    obtain ⟨h1,h2⟩ := ih (out.1.push e,out.2.push (physicalEdgeRow G e))
    exact ⟨by simpa only [physicalEdgeRow,Array.toList_push,List.append_assoc,List.singleton_append] using h1,
      by simpa only [physicalEdgeRow,Array.toList_push,List.append_assoc,List.singleton_append,List.map_cons] using h2⟩

theorem copyPhysicalEdgeRows_cost (edges : List (Fin G.m)) (out) :
    (copyPhysicalEdgeRows G edges out).cost=12*edges.length := by
  induction edges generalizing out with
  | nil => rfl
  | cons e rest ih =>
    simp only [copyPhysicalEdgeRows,Comp.cost,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    change 1+3+(2+6)+(copyPhysicalEdgeRows G rest _).cost=12*(rest.length+1)
    rw [ih]
    omega

structure StoredPhysicalEdgeRows (edges : List (Fin G.m)) where
  ids : Array (Fin G.m)
  records : Array (StoredRuntimeTreeEdge G.n)
  ids_eq : ids.toList=edges
  records_eq : records.toList=edges.map (physicalEdgeRow G)

def buildStoredPhysicalEdgeRows (edges : List (Fin G.m)) : Comp (StoredPhysicalEdgeRows G edges) :=
  let run := copyPhysicalEdgeRows G edges (#[],#[])
  { val := ⟨run.val.1,run.val.2,by simpa using (copyPhysicalEdgeRows_val G edges (#[],#[])).1,
      by simpa using (copyPhysicalEdgeRows_val G edges (#[],#[])).2⟩
    trace := run.trace }

@[simp] theorem buildStoredPhysicalEdgeRows_cost (edges : List (Fin G.m)) :
    (buildStoredPhysicalEdgeRows G edges).cost=12*edges.length := copyPhysicalEdgeRows_cost G edges (#[],#[])

namespace StoredPhysicalEdgeRows
variable {G} {edges : List (Fin G.m)} (data : StoredPhysicalEdgeRows G edges)

theorem ids_size : data.ids.size=edges.length := by
  simpa only [Array.length_toList] using congrArg List.length data.ids_eq

theorem records_size : data.records.size=edges.length := by
  simpa only [Array.length_toList,List.length_map] using congrArg List.length data.records_eq

theorem sizes_equal : data.ids.size=data.records.size := data.ids_size.trans data.records_size.symm

def origin (e : Fin data.records.size) : Fin G.m :=
  data.ids[e.val]'(by rw [data.sizes_equal];exact e.isLt)

theorem records_map : data.records=data.ids.map (physicalEdgeRow G) := by
  apply Array.toList_inj.mp
  rw [Array.toList_map,data.ids_eq,data.records_eq]

theorem record_origin (e : Fin data.records.size) :
    data.records[e.val]=physicalEdgeRow G (data.origin e) := by
  have hi : e.val<data.ids.size := by rw [data.sizes_equal];exact e.isLt
  have h := congrArg (fun a : Array (StoredRuntimeTreeEdge G.n) => a[e.val]?) data.records_map
  simp only [Array.getElem?_eq_getElem e.isLt,Array.getElem?_map,
    Array.getElem?_eq_getElem hi,Option.map_some] at h
  exact Option.some.inj h

theorem origin_list (e : Fin data.records.size) :
    data.origin e=edges[e.val]'(by rw [←data.records_size];exact e.isLt) := by
  have hi : e.val<data.ids.size := by rw [data.sizes_equal];exact e.isLt
  have hj : e.val<edges.length := by rw [←data.records_size];exact e.isLt
  have h := congrArg (fun es : List (Fin G.m) => es[e.val]?) data.ids_eq
  have hleft : data.ids.toList[e.val]?=some (data.origin e) := by
    rw [List.getElem?_eq_getElem (by simpa only [Array.length_toList] using hi)]
    rfl
  rw [hleft,List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem exists_origin {e : Fin G.m} (he : e∈edges) :
    ∃i : Fin data.records.size,data.origin i=e := by
  have hm : e∈data.ids.toList := data.ids_eq.symm ▸ he
  obtain ⟨i,hi,hget⟩ := List.getElem_of_mem hm
  have hir : i<data.records.size := by
    simpa only [Array.length_toList,data.sizes_equal] using hi
  refine ⟨⟨i,hir⟩,?_⟩
  simpa only [origin,Array.getElem_toList] using hget

end StoredPhysicalEdgeRows
end SSSP.Local
