import SSSP.Local.SingleCopyStoredGraph

/-! Package the copied small-branch arc table and actual incidence buckets as
a state graph. Equality to the single-copy specification is proof-only. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable (G : PosGraph)

private theorem storedStateGraph_ext {phys : Multigraph} (D E : StateGraph phys)
    (hN : D.N=E.N) (hM : D.M=E.M)
    (hs : HEq D.src E.src) (ht : HEq D.dst E.dst) (hw : HEq D.len E.len)
    (hp : HEq D.proj E.proj) (ha : HEq D.outAdj E.outAdj) : D=E := by
  cases D
  cases E
  cases hN
  cases hM
  cases eq_of_heq hs
  cases eq_of_heq ht
  cases eq_of_heq hw
  cases eq_of_heq hp
  cases eq_of_heq ha
  rfl

noncomputable def buildSingleCopyStateGraph : Comp {D : StateGraph G.toMultigraph //D=singleCopyStateGraph G} := by
  let table:=buildSingleCopyArcTable G
  let adjacency:=buildBuckets (fun i : Fin (2*G.m)=>(table.val.val i).1) id (List.finRange (2*G.m))
  have hs : ∀i,(table.val.val i).1=(singleCopyStateGraph G).src i := fun i=>congrArg Prod.fst (table.val.property i)
  have ht : ∀i,(table.val.val i).2.1=(singleCopyStateGraph G).dst i := fun i=>congrArg (fun r=>r.2.1) (table.val.property i)
  have hw : ∀i,(table.val.val i).2.2=(singleCopyStateGraph G).len i := fun i=>congrArg (fun r=>r.2.2) (table.val.property i)
  let graph : StateGraph G.toMultigraph := {
    N:=G.n
    M:=2*G.m
    src:=fun i=>(table.val.val i).1
    dst:=fun i=>(table.val.val i).2.1
    len:=fun i=>(table.val.val i).2.2
    len_nonneg:=fun i=>by rw [hw];exact (singleCopyStateGraph G).len_nonneg i
    proj:=id
    arc_feasible:=fun i=>by rw [hs,ht,hw];exact (singleCopyStateGraph G).arc_feasible i
    outAdj:=adjacency.val
    outAdj_mem:=by
      intro x e
      rw [buildBuckets_val]
      simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,id_eq]
      constructor
      · rintro ⟨i,hi,rfl⟩;exact of_decide_eq_true hi
      · intro he;exact ⟨e,decide_eq_true he,rfl⟩
    outAdj_nodup:=by
      intro x
      rw [buildBuckets_val]
      simpa only [List.map_id] using (List.nodup_finRange (2*G.m)).filter _
    outAdj_sum_len:=by
      change (∑x : Fin G.n,(adjacency.val x).length)=2*G.m
      dsimp only [adjacency]
      simp_rw [buildBuckets_val]
      exact (bucket_sum_length (fun i : Fin (2*G.m)=>(table.val.val i).1) id
        (List.finRange (2*G.m))).trans (List.length_finRange (n:=2*G.m)) }
  have htable : table.val.val=singleCopyArcValue G := funext table.val.property
  have hadj : adjacency.val=(singleCopyStateGraph G).outAdj := by
    funext x
    rw [buildBuckets_val]
    simp only [hs,List.map_id,singleCopyStateGraph]
  have hgraph : graph=singleCopyStateGraph G := by
    apply storedStateGraph_ext graph (singleCopyStateGraph G) rfl rfl
    · exact heq_of_eq (funext hs)
    · exact heq_of_eq (funext ht)
    · exact heq_of_eq (funext hw)
    · rfl
    · exact heq_of_eq hadj
  exact ⟨⟨graph,hgraph⟩,table.trace++adjacency.trace⟩

 theorem buildSingleCopyStateGraph_cost : (buildSingleCopyStateGraph G).cost≤G.n+40*G.m+1 := by
  have ht:=buildSingleCopyArcTable_cost G
  have ha:=buildBuckets_cost (fun i : Fin (2*G.m)=>((buildSingleCopyArcTable G).val.val i).1) id (List.finRange (2*G.m))
  simp only [List.length_finRange] at ha
  simp only [buildSingleCopyStateGraph,Comp.cost,List.length_append]
  change (buildSingleCopyArcTable G).cost+(buildBuckets _ _ _).cost≤_
  omega
end SSSP.Local
