import SSSP.Local.RuntimeSeparateCoverage

/-! Significant unaligned-block selected edges, rewritten to actual tiny
representatives before the middle forest. The scan performs the real cutoff
comparison and reads both returned component labels and stored embeddings. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)

structure RuntimeMiddleJoinSource (B : Fin computed.prepared.partition.size) where
  edge : Fin (computed.trees B).block.graph.m
  source : Fin computed.prepared.packing.arrays.inverse.size
  target : Fin computed.prepared.packing.arrays.inverse.size
  weight : ℝ
  selected : edge∈(computed.trees B).selected
  source_eq : source=(computed.trees B).block.embed
    ((prelude.components B).components.representative ((computed.trees B).block.graph.u edge))
  target_eq : target=(computed.trees B).block.embed
    ((prelude.components B).components.representative ((computed.trees B).block.graph.v edge))
  weight_eq : weight=(computed.trees B).block.graph.w edge
  above : (prelude.cutoffs.2 B).value≤weight

noncomputable def readRuntimeMiddleJoinSources (B : Fin computed.prepared.partition.size) :
    (edges : List (Fin (computed.trees B).block.graph.m)) →
      (∀e∈edges,e∈(computed.trees B).selected) →Comp (List (RuntimeMiddleJoinSource p prelude B))
  | [],_ =>Comp.pure []
  | e::rest,he =>by
    let block := (computed.trees B).block
    let weight := Comp.emit .arrayRead (block.graph.w e)
    let cutoff := Comp.emit .arrayRead ((prelude.cutoffs.2 B).value)
    let keep := Comp.realLe cutoff.val weight.val
    let branch := Comp.emit .branch keep.val
    let head : Comp (Option (RuntimeMiddleJoinSource p prelude B)) := if take : branch.val=true then by
      have hw : (prelude.cutoffs.2 B).value≤block.graph.w e := of_decide_eq_true take
      let u := Comp.emit .arrayRead (block.graph.u e)
      let v := Comp.emit .arrayRead (block.graph.v e)
      let ru := Comp.emit .arrayRead ((prelude.components B).components.representative u.val)
      let rv := Comp.emit .arrayRead ((prelude.components B).components.representative v.val)
      let source := Comp.emit .arrayRead (block.embed ru.val)
      let target := Comp.emit .arrayRead (block.embed rv.val)
      let record := Comp.emitN .arrayWrite 4 (e,source.val,target.val,weight.val)
      exact {val:=some {
        edge:=record.val.1
        source:=record.val.2.1
        target:=record.val.2.2.1
        weight:=record.val.2.2.2
        selected:=he e List.mem_cons_self
        source_eq:=rfl
        target_eq:=rfl
        weight_eq:=rfl
        above:=hw },trace:=u.trace++v.trace++ru.trace++rv.trace++source.trace++target.trace++record.trace}
      else Comp.pure none
    let tail := readRuntimeMiddleJoinSources B rest (fun f hf =>he f (List.mem_cons_of_mem _ hf))
    let output := match head.val with
      | none =>Comp.pure tail.val
      | some source =>Comp.emit .arrayWrite (source::tail.val)
    exact {val:=output.val,trace:=weight.trace++cutoff.trace++keep.trace++branch.trace++head.trace++tail.trace++output.trace}

 theorem readRuntimeMiddleJoinSources_length (B : Fin computed.prepared.partition.size)
    (edges : List (Fin (computed.trees B).block.graph.m)) (he : ∀e∈edges,e∈(computed.trees B).selected) :
    (readRuntimeMiddleJoinSources p prelude B edges he).val.length≤edges.length := by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    have ht := ih (fun f hf =>he f (List.mem_cons_of_mem _ hf))
    unfold readRuntimeMiddleJoinSources
    simp only [Comp.emit_val,Comp.emitN_val]
    split <;> simp only [Comp.emit_val,Comp.emitN_val,Comp.pure_val,List.length_cons]
    all_goals omega

 theorem readRuntimeMiddleJoinSources_edgeIDs (B : Fin computed.prepared.partition.size)
    (edges : List (Fin (computed.trees B).block.graph.m)) (he : ∀e∈edges,e∈(computed.trees B).selected) :
    (readRuntimeMiddleJoinSources p prelude B edges he).val.map RuntimeMiddleJoinSource.edge=
      edges.filter (fun e =>decide ((prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e)) := by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    unfold readRuntimeMiddleJoinSources
    simp only [Comp.emit_val,Comp.emitN_val,Comp.realLe]
    by_cases hw : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e <;>
      simp only [hw,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,dite_true,dite_false,
        Comp.emit_val,Comp.emitN_val,Comp.pure_val,List.map_cons,ih,List.filter_cons]

 theorem readRuntimeMiddleJoinSources_cost (B : Fin computed.prepared.partition.size)
    (edges : List (Fin (computed.trees B).block.graph.m)) (he : ∀e∈edges,e∈(computed.trees B).selected) :
    (readRuntimeMiddleJoinSources p prelude B edges he).cost≤15*edges.length := by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    have ht := ih (fun f hf =>he f (List.mem_cons_of_mem _ hf))
    unfold readRuntimeMiddleJoinSources
    simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,Comp.realLe,
      List.length_cons,List.length_nil,List.length_replicate]
    split
    · simp only [List.length_append,Comp.emit,Comp.emitN,List.length_replicate,List.length_cons,List.length_nil]
      change (readRuntimeMiddleJoinSources p prelude B rest _).trace.length≤_ at ht
      omega
    · simp only [Comp.pure,List.length_append,List.length_nil,Nat.add_zero]
      change (readRuntimeMiddleJoinSources p prelude B rest _).trace.length≤_ at ht
      omega

end SSSP.Local
