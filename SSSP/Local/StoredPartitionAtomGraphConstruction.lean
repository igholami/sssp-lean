import SSSP.Local.StoredPartitionAtomGraphs
import SSSP.Primitives.PreparedMST

/-! Materialize atom endpoint/weight rows, incidence lists and physical
projection arrays from returned partition tables. Every actual pass is retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def graphOfAtomRows {n m : ℕ} (rows : Fin m → PartitionAtomInput.ArcRow n)
    (nonnegative : ∀e,0≤(rows e).weight) : Multigraph where
  n := n
  m := m
  u := fun e => (rows e).source
  v := fun e => (rows e).target
  w := fun e => (rows e).weight
  w_nonneg := nonnegative
  adj := fun v => (List.finRange m).filter (fun e => decide ((rows e).source=v ∨ (rows e).target=v))
  adj_mem := by intro v e;simp
  adj_nodup := fun _ => (List.nodup_finRange _).filter _
  adj_sum_len := by
    have hcount : ∀v : Fin n,
        ((List.finRange m).filter (fun e => decide ((rows e).source=v ∨ (rows e).target=v))).length=
          ∑e : Fin m,if (rows e).source=v ∨ (rows e).target=v then 1 else 0 := by
      intro v
      rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      rw [show ((List.finRange m).filter _).toFinset=
        Finset.univ.filter (fun e : Fin m => (rows e).source=v ∨ (rows e).target=v) by ext e;simp]
      rw [Finset.card_filter]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑_e : Fin m,2 := by
        apply Finset.sum_le_sum
        intro e _
        calc
          _ ≤ ∑v : Fin n,((if (rows e).source=v then 1 else 0)+(if (rows e).target=v then 1 else 0)) := by
            apply Finset.sum_le_sum
            intro v _
            split_ifs <;> omega
          _ = 2 := by rw [Finset.sum_add_distrib];simp [Finset.sum_ite_eq]
      _ = 2*m := by simp [mul_comm]

theorem graphOfAtomRows_eq {n m : ℕ} (a b : Fin m → PartitionAtomInput.ArcRow n)
    (ha : ∀e,0≤(a e).weight) (hb : ∀e,0≤(b e).weight) (h : a=b) :
    graphOfAtomRows a ha=graphOfAtomRows b hb := by cases h;rfl

namespace PartitionAtomInput
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ} (input : PartitionAtomInput D k)

noncomputable def rowsSpec (p : Fin k) (i : Fin (input.arcs p).length) :
    ArcRow (input.packing.inverse p).size := input.arcSpec p ((input.arcs p)[i.val]) (List.getElem_mem i.isLt)

noncomputable def graphSpec (p : Fin k) : Multigraph :=
  graphOfAtomRows (input.rowsSpec p) (fun i => D.len_nonneg ((input.arcs p)[i.val]))

private theorem arcArray_get (p : Fin k) (array : Array (Fin D.M))
    (hlist : array.toList=input.arcs p) (i : Fin (input.arcs p).length) :
    array[i.val]'(by have h := congrArg List.length hlist;simp only [Array.length_toList] at h;omega)=
      (input.arcs p)[i.val] := by
  have hi : i.val<array.size := by
    have h := congrArg List.length hlist
    simp only [Array.length_toList] at h
    omega
  have h := congrArg (fun xs : List (Fin D.M) => xs[i.val]?) hlist
  simpa only [Array.getElem?_toList,Array.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt,
    Option.some.injEq] using h

noncomputable def readArcAt (p : Fin k) (array : Array (Fin D.M))
    (hlist : array.toList=input.arcs p) (i : Fin (input.arcs p).length) :
    Comp (ArcRow (input.packing.inverse p).size) := by
  have hi : i.val<array.size := by
    have h := congrArg List.length hlist
    simp only [Array.length_toList] at h
    omega
  let edge := Comp.emit .arrayRead array[i.val]
  have he : edge.val∈input.arcs p := by
    rw [show edge.val=(input.arcs p)[i.val] from input.arcArray_get p array hlist i]
    exact List.getElem_mem i.isLt
  let row := input.readArc p edge.val he
  exact ⟨row.val,edge.trace++row.trace⟩

@[simp] theorem readArcAt_val (p : Fin k) (array : Array (Fin D.M))
    (hlist : array.toList=input.arcs p) (i : Fin (input.arcs p).length) :
    (input.readArcAt p array hlist i).val=input.rowsSpec p i := by
  have hi : i.val<array.size := by
    have h := congrArg List.length hlist
    simp only [Array.length_toList] at h
    omega
  have heq := input.arcArray_get p array hlist i
  have he : array[i.val]∈input.arcs p := by rw [heq];exact List.getElem_mem i.isLt
  have hcongr : input.arcSpec p array[i.val] he=
      input.arcSpec p (input.arcs p)[i.val] (List.getElem_mem i.isLt) := by
    have general : ∀ (e f : Fin D.M) (he : e∈input.arcs p) (hf : f∈input.arcs p),
        e=f → input.arcSpec p e he=input.arcSpec p f hf := by
      intro e f he hf h
      cases h
      rfl
    exact general _ _ _ _ heq
  simpa only [readArcAt,readArc_val,Comp.emit_val,rowsSpec] using hcongr

@[simp] theorem readArcAt_cost (p : Fin k) (array : Array (Fin D.M))
    (hlist : array.toList=input.arcs p) (i : Fin (input.arcs p).length) :
    (input.readArcAt p array hlist i).cost=11 := by
  unfold readArcAt
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+(input.readArc p _ _).cost=11
  rw [readArc_cost]

noncomputable def readProjection (p : Fin k) (v : Fin (input.packing.inverse p).size) : Comp (Fin phys.n) :=
  Comp.bind (Comp.emit .arrayRead (input.packing.inverse p)[v.val]) fun state =>
    Comp.bind (Comp.emit .arrayRead (D.proj state)) fun projected => Comp.emit .arrayWrite projected

@[simp] theorem readProjection_val (p : Fin k) (v : Fin (input.packing.inverse p).size) :
    (input.readProjection p v).val=D.proj (input.packing.inverse p)[v.val] := rfl
@[simp] theorem readProjection_cost (p : Fin k) (v : Fin (input.packing.inverse p).size) :
    (input.readProjection p v).cost=3 := rfl

structure StoredPartGraph (p : Fin k) where
  graph : Multigraph
  graph_eq : graph=input.graphSpec p
  arcIDs : Array (Fin D.M)
  arcIDs_eq : arcIDs.toList=input.arcs p
  edge_count : arcIDs.size=graph.m
  projection : Fin graph.n → Fin phys.n
  projection_eq : ∀v,projection v=D.proj (input.packing.inverse p)[
    (Fin.cast (congrArg Multigraph.n graph_eq) v).val]

noncomputable def buildPartGraph (p : Fin k) : Comp (input.StoredPartGraph p) := by
  let array := copyWordListToArray (input.arcs p) #[]
  have harray : array.val.toList=input.arcs p := by
    simpa only [Array.toList_empty,List.nil_append] using copyWordListToArray_val (input.arcs p) #[]
  let rows := buildDependentTable (input.readArcAt p array.val harray)
  have hrows : rows.val=input.rowsSpec p := funext (fun i => by rw [buildDependentTable_val,readArcAt_val])
  have hnonneg : ∀i,0≤(rows.val i).weight := by
    intro i
    rw [hrows]
    exact D.len_nonneg ((input.arcs p)[i.val])
  let raw := graphOfAtomRows rows.val hnonneg
  let graph := prepareAdjacency raw (fun _ => rfl)
  let projection := buildDependentTable (input.readProjection p)
  have hraw : raw=input.graphSpec p := graphOfAtomRows_eq _ _ _ _ hrows
  have hg : graph.val.val=input.graphSpec p := graph.val.property.trans hraw
  exact {
    val := {
      graph := graph.val.val
      graph_eq := hg
      arcIDs := array.val
      arcIDs_eq := harray
      edge_count := by
        have h := congrArg List.length harray
        simp only [Array.length_toList] at h
        have hm := congrArg Multigraph.m hg
        change graph.val.val.m=(input.arcs p).length at hm
        omega
      projection := fun v => projection.val (Fin.cast (congrArg Multigraph.n hg) v)
      projection_eq := fun v => by rw [buildDependentTable_val,readProjection_val] }
    trace := array.trace++rows.trace++graph.trace++projection.trace }

 theorem buildPartGraph_cost (p : Fin k) :
    (input.buildPartGraph p).cost≤6*(input.packing.inverse p).size+22*(input.arcs p).length := by
  have hrows : ∀array harray,
      (buildDependentTable (input.readArcAt p array harray)).cost=13*(input.arcs p).length := by
    intro array harray
    rw [buildDependentTable_cost]
    simp only [readArcAt_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  have hproj : (buildDependentTable (input.readProjection p)).cost=5*(input.packing.inverse p).size := by
    rw [buildDependentTable_cost]
    simp only [readProjection_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  let array := copyWordListToArray (input.arcs p) #[]
  have harray : array.val.toList=input.arcs p := by
    simpa only [Array.toList_empty,List.nil_append] using copyWordListToArray_val (input.arcs p) #[]
  let rows := buildDependentTable (input.readArcAt p array.val harray)
  have hvalue : rows.val=input.rowsSpec p := funext (fun i => by rw [buildDependentTable_val,readArcAt_val])
  have hnonneg : ∀i,0≤(rows.val i).weight := by
    intro i
    rw [hvalue]
    exact D.len_nonneg ((input.arcs p)[i.val])
  let raw := graphOfAtomRows rows.val hnonneg
  have hi := buildIncidences_cost raw.u raw.v (List.finRange raw.m)
  change (buildIncidences raw.u raw.v (List.finRange raw.m)).cost≤
    (input.packing.inverse p).size+7*(List.finRange (input.arcs p).length).length at hi
  simp only [List.length_finRange] at hi
  unfold buildPartGraph
  simp only [Comp.cost,List.length_append]
  change array.cost+rows.cost+(prepareAdjacency raw (fun _ => rfl)).cost+
    (buildDependentTable (input.readProjection p)).cost≤_
  rw [show array.cost=2*(input.arcs p).length from copyWordListToArray_cost _ _,
    show rows.cost=13*(input.arcs p).length from hrows array.val harray,hproj,prepareAdjacency_cost]
  omega

namespace StoredPartGraph
variable {input} {p : Fin k} (out : input.StoredPartGraph p)

noncomputable def state (v : Fin out.graph.n) : Fin D.N :=
  (input.packing.inverse p)[(Fin.cast (congrArg Multigraph.n out.graph_eq) v).val]

def arc (e : Fin out.graph.m) : Fin D.M := out.arcIDs[e.val]'(by have h := out.edge_count;have he := e.isLt;omega)

noncomputable def stateEquiv : {v : Fin D.N //input.part v=p} ≃ Fin out.graph.n :=
  (input.vertexEquiv p).trans (finCongr (congrArg Multigraph.n out.graph_eq)).symm

@[simp] theorem stateEquiv_symm_val (v : Fin out.graph.n) :
    (out.stateEquiv.symm v).val=out.state v := rfl

theorem state_injective : Function.Injective out.state := by
  intro a b he
  apply out.stateEquiv.symm.injective
  exact Subtype.ext he

theorem state_part (v : Fin out.graph.n) : input.part (out.state v)=p :=
  (out.stateEquiv.symm v).property

@[simp] theorem projection_state (v : Fin out.graph.n) : out.projection v=D.proj (out.state v) :=
  out.projection_eq v

 theorem state_source (e : Fin out.graph.m) : out.state (out.graph.u e)=D.src (out.arc e) := by
  rcases out with ⟨graph,hgraph,array,harray,hcount,projection,hproj⟩
  cases hgraph
  change array.size=(input.arcs p).length at hcount
  have he := e.isLt
  change e.val<(input.arcs p).length at he
  have hi : e.val<array.size := by omega
  have hsrc := (input.arcs_sound p ((input.arcs p)[e.val]) (List.getElem_mem he)).1
  change (input.packing.inverse p)[
    (input.identifier p (D.src (input.arcs p)[e.val]) hsrc).val]=D.src array[e.val]
  rw [input.arcArray_get p array harray e]
  exact input.identifier_inverse p _ _

 theorem state_target (e : Fin out.graph.m) : out.state (out.graph.v e)=D.dst (out.arc e) := by
  rcases out with ⟨graph,hgraph,array,harray,hcount,projection,hproj⟩
  cases hgraph
  change array.size=(input.arcs p).length at hcount
  have he := e.isLt
  change e.val<(input.arcs p).length at he
  have hi : e.val<array.size := by omega
  have hdst := (input.arcs_sound p ((input.arcs p)[e.val]) (List.getElem_mem he)).2.1
  change (input.packing.inverse p)[
    (input.identifier p (D.dst (input.arcs p)[e.val]) hdst).val]=D.dst array[e.val]
  rw [input.arcArray_get p array harray e]
  exact input.identifier_inverse p _ _

 theorem weight_eq (e : Fin out.graph.m) : out.graph.w e=D.len (out.arc e) := by
  rcases out with ⟨graph,hgraph,array,harray,hcount,projection,hproj⟩
  cases hgraph
  change array.size=(input.arcs p).length at hcount
  have he := e.isLt
  change e.val<(input.arcs p).length at he
  have hi : e.val<array.size := by omega
  change D.len (input.arcs p)[e.val]=D.len array[e.val]
  rw [input.arcArray_get p array harray e]

 theorem edge_feasible (e : Fin out.graph.m) :
    phys.dist (out.projection (out.graph.u e)) (out.projection (out.graph.v e))≤(out.graph.w e : WithTop ℝ) := by
  rw [out.projection_state,out.projection_state,out.state_source,out.state_target,out.weight_eq]
  exact D.arc_feasible (out.arc e)

end StoredPartGraph

end PartitionAtomInput
end SSSP.Local
