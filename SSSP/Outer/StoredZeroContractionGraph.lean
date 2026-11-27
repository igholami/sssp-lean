import SSSP.Outer.StoredZeroContractionEdges

/-! Build contracted incidence lists from retained edge records and keep their
original IDs available for all projection and lifting proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem incidenceFilter_sum_le {n m : ℕ} (src dst : Fin m → Fin n) :
    (∑ x : Fin n,((List.finRange m).filter (fun e => decide (src e=x ∨ dst e=x))).length)≤2*m := by
  have hcount : ∀ x : Fin n,
      ((List.finRange m).filter (fun e => decide (src e=x ∨ dst e=x))).length=
        ∑ e : Fin m,if src e=x ∨ dst e=x then 1 else 0 := by
    intro x
    have hh : ((List.finRange m).filter (fun e => decide (src e=x ∨ dst e=x))).length=
        (Finset.univ.filter (fun e : Fin m => src e=x ∨ dst e=x)).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1
      ext e
      simp
    rw [hh,Finset.card_filter]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  calc (∑ e : Fin m,∑ x : Fin n,if src e=x ∨ dst e=x then 1 else 0)
      ≤ ∑ e : Fin m,∑ x : Fin n,((if src e=x then 1 else 0)+(if dst e=x then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro e he
        apply Finset.sum_le_sum
        intro x hx
        split_ifs <;> omega
    _ = ∑ _e : Fin m,(1+1) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq]
      simp
    _ = 2*m := by simp [mul_comm]

structure StoredZeroGraphData (G : Multigraph) {s : Fin G.n} (partition : StoredZeroPartition G s) where
  records : Array (StoredZeroEdge G partition)
  adjacency : Fin partition.size → List (Fin records.size)
  adjacency_eq : ∀ x,adjacency x=(List.finRange records.size).filter
    (fun e => decide ((records[e.val]).src=x ∨ (records[e.val]).dst=x))
  complete : ∀ e a b,partition.projection (G.u e)=some a →
    partition.projection (G.v e)=some b → a≠b → ∃ i : Fin records.size,(records[i.val]).original=e
  size_le : records.size≤G.m

def StoredZeroGraphData.graph {G : Multigraph} {s : Fin G.n} {partition : StoredZeroPartition G s}
    (data : StoredZeroGraphData G partition) : Multigraph where
  n := partition.size
  m := data.records.size
  u := fun e => (data.records[e.val]).src
  v := fun e => (data.records[e.val]).dst
  w := fun e => (data.records[e.val]).weight
  w_nonneg := fun e => (data.records[e.val]).weight_pos.le
  adj := data.adjacency
  adj_mem := by intro x e;rw [data.adjacency_eq];simp
  adj_nodup := fun x => by rw [data.adjacency_eq];exact (List.nodup_finRange _).filter _
  adj_sum_len := by
    simp_rw [data.adjacency_eq]
    exact incidenceFilter_sum_le (fun e => (data.records[e.val]).src) (fun e => (data.records[e.val]).dst)

def StoredZeroGraphData.original {G : Multigraph} {s : Fin G.n} {partition : StoredZeroPartition G s}
    (data : StoredZeroGraphData G partition) (e : Fin data.graph.m) : Fin G.m :=
  (data.records[e.val]).original

@[simp] theorem StoredZeroGraphData.src_eq {G : Multigraph} {s : Fin G.n}
    {partition : StoredZeroPartition G s} (data : StoredZeroGraphData G partition) (e : Fin data.graph.m) :
    partition.projection (G.u (data.original e))=some (data.graph.u e) := (data.records[e.val]).src_eq

@[simp] theorem StoredZeroGraphData.dst_eq {G : Multigraph} {s : Fin G.n}
    {partition : StoredZeroPartition G s} (data : StoredZeroGraphData G partition) (e : Fin data.graph.m) :
    partition.projection (G.v (data.original e))=some (data.graph.v e) := (data.records[e.val]).dst_eq

@[simp] theorem StoredZeroGraphData.weight_eq {G : Multigraph} {s : Fin G.n}
    {partition : StoredZeroPartition G s} (data : StoredZeroGraphData G partition) (e : Fin data.graph.m) :
    data.graph.w e=G.w (data.original e) := (data.records[e.val]).weight_eq

theorem StoredZeroGraphData.weight_pos {G : Multigraph} {s : Fin G.n}
    {partition : StoredZeroPartition G s} (data : StoredZeroGraphData G partition) (e : Fin data.graph.m) :
    0<data.graph.w e := (data.records[e.val]).weight_pos

noncomputable def buildStoredZeroGraphData (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) : Comp (StoredZeroGraphData G partition) := by
  let edges := collectStoredZeroEdges G partition (List.finRange G.m)
  let records := copyWordListToArray edges.val #[]
  let src := fun e : Fin records.val.size => (records.val[e.val]).src
  let dst := fun e : Fin records.val.size => (records.val[e.val]).dst
  let adjacency := buildIncidences src dst (List.finRange records.val.size)
  have hlist : records.val.toList=edges.val := by simp only [records,copyWordListToArray_val,Array.toList_empty,List.nil_append]
  have hsize : records.val.size=edges.val.length := by
    simpa only [Array.length_toList] using congrArg List.length hlist
  have horig := collectStoredZeroEdges_originals G partition (List.finRange G.m)
  have hlen : edges.val.length≤G.m := by
    have hh := congrArg List.length horig
    have hf := List.length_filter_le (keepStoredZeroEdge G partition) (List.finRange G.m)
    simp only [List.length_map,List.length_finRange] at hh hf
    change edges.val.length=((List.finRange G.m).filter (keepStoredZeroEdge G partition)).length at hh
    omega
  have hc : ∀ e a b,partition.projection (G.u e)=some a →
      partition.projection (G.v e)=some b → a≠b → ∃ i : Fin records.val.size,(records.val[i.val]).original=e := by
    intro e a b ha hb hab
    have hk : keepStoredZeroEdge G partition e=true := by simp [keepStoredZeroEdge,ha,hb,hab]
    have hm : e∈edges.val.map StoredZeroEdge.original := by
      rw [horig]
      exact List.mem_filter.mpr ⟨List.mem_finRange e,hk⟩
    obtain ⟨record,hr,he⟩ := List.mem_map.mp hm
    have hr' : record∈records.val.toList := hlist.symm ▸ hr
    obtain ⟨i,hi,hget⟩ := List.getElem_of_mem hr'
    have hi' : i<records.val.size := by simpa only [Array.length_toList] using hi
    have hget' : records.val[i]'hi'=record := by simpa only [Array.getElem_toList] using hget
    exact ⟨⟨i,hi'⟩,by rw [hget',he]⟩
  exact {
    val := {
      records := records.val
      adjacency := adjacency.val
      adjacency_eq := fun x => buildIncidences_val src dst (List.finRange records.val.size) x
      complete := hc
      size_le := hsize.le.trans hlen }
    trace := edges.trace++records.trace++adjacency.trace }

theorem buildStoredZeroGraphData_originals (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) :
    ((buildStoredZeroGraphData G partition).val.records.toList.map StoredZeroEdge.original)=
      (List.finRange G.m).filter (keepStoredZeroEdge G partition) := by
  change ((copyWordListToArray (collectStoredZeroEdges G partition (List.finRange G.m)).val
    (#[] : Array (StoredZeroEdge G partition))).val.toList.map StoredZeroEdge.original)=_
  rw [copyWordListToArray_val]
  simp only [Array.toList_empty,List.nil_append]
  exact collectStoredZeroEdges_originals G partition (List.finRange G.m)

theorem buildStoredZeroGraphData_cost (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) :
    (buildStoredZeroGraphData G partition).cost≤partition.size+23*G.m := by
  let edges := collectStoredZeroEdges G partition (List.finRange G.m)
  let records := copyWordListToArray edges.val #[]
  let src := fun e : Fin records.val.size => (records.val[e.val]).src
  let dst := fun e : Fin records.val.size => (records.val[e.val]).dst
  have he := collectStoredZeroEdges_cost G partition (List.finRange G.m)
  have hc := copyWordListToArray_cost edges.val (#[] : Array (StoredZeroEdge G partition))
  have ha := buildIncidences_cost src dst (List.finRange records.val.size)
  have horig := congrArg List.length (collectStoredZeroEdges_originals G partition (List.finRange G.m))
  have hf := List.length_filter_le (keepStoredZeroEdge G partition) (List.finRange G.m)
  simp only [List.length_map,List.length_finRange] at horig hf he ha
  change edges.val.length=((List.finRange G.m).filter (keepStoredZeroEdge G partition)).length at horig
  have hsize : records.val.size=edges.val.length := by
    have hh := congrArg List.length (copyWordListToArray_val edges.val (#[] : Array (StoredZeroEdge G partition)))
    simpa only [Array.length_toList,List.length_append,Array.toList_empty,List.length_nil,Nat.zero_add] using hh
  unfold buildStoredZeroGraphData
  simp only [Comp.cost,List.length_append]
  change edges.cost+records.cost+(buildIncidences src dst (List.finRange records.val.size)).cost≤_
  change edges.cost≤14*G.m at he
  change records.cost=2*edges.val.length at hc
  omega

end SSSP.Outer
