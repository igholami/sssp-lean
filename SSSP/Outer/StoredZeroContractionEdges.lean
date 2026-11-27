import SSSP.Outer.StoredZeroPartition
import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.EulerTourConstruction

/-! Retain original edge IDs, projected endpoints, and copied weights in the
actual edge stream of a zero-component quotient. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

structure StoredZeroEdge (G : Multigraph) {s : Fin G.n} (partition : StoredZeroPartition G s) where
  original : Fin G.m
  src : Fin partition.size
  dst : Fin partition.size
  weight : ℝ
  src_eq : partition.projection (G.u original)=some src
  dst_eq : partition.projection (G.v original)=some dst
  different : src≠dst
  weight_eq : weight=G.w original

def keepStoredZeroEdge (G : Multigraph) {s : Fin G.n} (partition : StoredZeroPartition G s)
    (e : Fin G.m) : Bool :=
  match partition.projection (G.u e),partition.projection (G.v e) with
  | some a,some b => decide (a≠b)
  | _,_ => false

noncomputable def readStoredZeroEdge (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) (e : Fin G.m) : Comp (Option (StoredZeroEdge G partition)) :=
  let original := Comp.emit .arrayRead e
  let src := Comp.emit .arrayRead (G.u original.val)
  let dst := Comp.emit .arrayRead (G.v original.val)
  let source := Comp.emit .arrayRead (partition.projection src.val)
  let target := Comp.emit .arrayRead (partition.projection dst.val)
  let decodedSource := Comp.emit .branch source.val
  let decodedTarget := Comp.emit .branch target.val
  let work : Comp (Option (StoredZeroEdge G partition)) := match hs : decodedSource.val,ht : decodedTarget.val with
    | some a,some b =>
      let different := Comp.emit .wordCmp (decide (a≠b))
      let kept : Comp (Option (StoredZeroEdge G partition)) := if hab : a≠b then
        let weight := Comp.emit .realCopy (G.w original.val)
        let edge : StoredZeroEdge G partition := {
          original := original.val
          src := a
          dst := b
          weight := weight.val
          src_eq := hs
          dst_eq := ht
          different := hab
          weight_eq := rfl }
        let record := Comp.emitN .arrayWrite 4 (some edge)
        {val := record.val,trace := weight.trace++record.trace}
        else Comp.pure none
      {val := kept.val,trace := different.trace++kept.trace}
    | _,_ => Comp.pure none
  {val := work.val,trace := original.trace++src.trace++dst.trace++source.trace++target.trace++
    decodedSource.trace++decodedTarget.trace++work.trace}

@[simp] theorem readStoredZeroEdge_isSome (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) (e : Fin G.m) :
    (readStoredZeroEdge G partition e).val.isSome=keepStoredZeroEdge G partition e := by
  unfold readStoredZeroEdge keepStoredZeroEdge
  simp only [Comp.emit_val,Comp.emitN_val]
  split <;> first | (split_ifs <;> simp_all [Comp.pure_val]) | simp_all [Comp.pure_val]

theorem readStoredZeroEdge_original (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) (e : Fin G.m) (record : StoredZeroEdge G partition)
    (hr : (readStoredZeroEdge G partition e).val=some record) : record.original=e := by
  unfold readStoredZeroEdge at hr
  simp only [Comp.emit_val,Comp.emitN_val] at hr
  split at hr
  all_goals first
    | contradiction
    | (split_ifs at hr <;> simp only [Comp.pure_val] at hr <;> first
      | contradiction
      | (have hh := congrArg (fun o : Option (StoredZeroEdge G partition) => o.map StoredZeroEdge.original) hr
         simpa only [Option.map_some,Option.some.injEq] using hh.symm))

theorem readStoredZeroEdge_cost (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) (e : Fin G.m) :
    (readStoredZeroEdge G partition e).cost≤13 := by
  unfold readStoredZeroEdge
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split <;> first
    | (split_ifs <;> simp only [Comp.pure,Comp.emit,Comp.emitN,List.length_append,
        List.length_cons,List.length_nil,List.length_replicate] <;> omega)
    | (simp only [Comp.pure,List.length_nil];omega)

noncomputable def collectStoredZeroEdges (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) : List (Fin G.m) → Comp (List (StoredZeroEdge G partition))
  | [] => Comp.pure []
  | e::rest =>
    Comp.bind (readStoredZeroEdge G partition e) fun record =>
    Comp.bind (collectStoredZeroEdges G partition rest) fun tail =>
      match record with
      | none => Comp.pure tail
      | some edge => Comp.emit .arrayWrite (edge::tail)

theorem collectStoredZeroEdges_originals (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) (edges : List (Fin G.m)) :
    ((collectStoredZeroEdges G partition edges).val.map StoredZeroEdge.original)=
      edges.filter (keepStoredZeroEdge G partition) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [collectStoredZeroEdges,Comp.bind_val']
    cases hr : (readStoredZeroEdge G partition e).val with
    | none =>
      have hk : keepStoredZeroEdge G partition e=false := by
        rw [← readStoredZeroEdge_isSome,hr];rfl
      simp [hr,hk,ih]
    | some record =>
      have hk : keepStoredZeroEdge G partition e=true := by
        rw [← readStoredZeroEdge_isSome,hr];rfl
      have he := readStoredZeroEdge_original G partition e record hr
      simp [hr,hk,ih,he]

theorem collectStoredZeroEdges_cost (G : Multigraph) {s : Fin G.n}
    (partition : StoredZeroPartition G s) (edges : List (Fin G.m)) :
    (collectStoredZeroEdges G partition edges).cost≤14*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hh:=readStoredZeroEdge_cost G partition e
    simp only [collectStoredZeroEdges,Comp.bind_cost',List.length_cons]
    cases hr : (readStoredZeroEdge G partition e).val <;>
      simp only [hr,Comp.bind_cost',Comp.pure_cost,Comp.emit_cost] <;> omega

theorem StoredZeroEdge.weight_pos {G : Multigraph} {s : Fin G.n}
    {partition : StoredZeroPartition G s} (edge : StoredZeroEdge G partition) : 0<edge.weight := by
  rw [edge.weight_eq]
  have hn := G.w_nonneg edge.original
  by_contra h
  push_neg at h
  have hw : G.w edge.original=0 := le_antisymm h hn
  have hu : G.Reachable s (G.u edge.original) :=
    (partition.present_iff _).mp (by rw [edge.src_eq];rfl)
  have hv : G.Reachable s (G.v edge.original) :=
    (partition.present_iff _).mp (by rw [edge.dst_eq];rfl)
  have hz : SameZeroComp G (G.u edge.original) (G.v edge.original) :=
    .single ⟨edge.original,Or.inl ⟨rfl,rfl⟩,hw⟩
  have he := (partition.same_iff _ _ hu hv).mpr hz
  rw [edge.src_eq,edge.dst_eq,Option.some.injEq] at he
  exact edge.different he

end SSSP.Outer
