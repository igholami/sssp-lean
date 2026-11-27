import SSSP.Primitives.PartitionMaterialization

/-! Materialize all vertices and only a supplied stored arc-ID list. This is
used for tag-filtered block graphs without re-enumerating semantic arcs. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def materializePartitionFromEdges {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) :
    Comp (MaterializedPartition n m k) :=
  Comp.bind (buildBuckets part id (List.finRange n)) fun vertices =>
  Comp.bind (readInternalPartArcs src dst part edges) fun records =>
  Comp.bind (buildBuckets Prod.fst Prod.snd records) fun arcs => Comp.pure ⟨vertices,arcs⟩

@[simp] theorem materializePartitionFromEdges_vertices {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) (p : Fin k) :
    (materializePartitionFromEdges src dst part edges).val.vertices p=
      (List.finRange n).filter (fun v => decide (part v=p)) := by
  simp [materializePartitionFromEdges,Comp.bind_val',buildBuckets_val]

@[simp] theorem materializePartitionFromEdges_mem_vertices {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) (p : Fin k) (v : Fin n) :
    v∈(materializePartitionFromEdges src dst part edges).val.vertices p ↔ part v=p := by
  simp [materializePartitionFromEdges_vertices]

@[simp] theorem materializePartitionFromEdges_arcs {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) (p : Fin k) :
    (materializePartitionFromEdges src dst part edges).val.arcs p=
      edges.filter (fun e => decide (part (src e)=p ∧ part (dst e)=p ∧ src e≠dst e)) := by
  simp only [materializePartitionFromEdges,Comp.bind_val',Comp.pure_val,buildBuckets_val,readInternalPartArcs_val]
  exact internalPartArcBucket src dst part edges p

 theorem materializePartitionFromEdges_mem_arcs {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) (p : Fin k) (e : Fin m) :
    e∈(materializePartitionFromEdges src dst part edges).val.arcs p ↔
      e∈edges ∧ part (src e)=p ∧ part (dst e)=p ∧ src e≠dst e := by
  simp [materializePartitionFromEdges_arcs]

 theorem materializePartitionFromEdges_cost {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) :
    (materializePartitionFromEdges src dst part edges).cost≤2*k+4*n+14*edges.length := by
  have hr := readInternalPartArcs_cost src dst part edges
  have hl : (readInternalPartArcs src dst part edges).val.length≤edges.length := by
    rw [readInternalPartArcs_val]
    exact List.length_filterMap_le _ _
  simp only [materializePartitionFromEdges,Comp.bind_cost',Comp.pure_cost,Comp.bind_val',
    buildBuckets_cost,List.length_finRange,Nat.add_zero]
  omega

end SSSP.Primitives
