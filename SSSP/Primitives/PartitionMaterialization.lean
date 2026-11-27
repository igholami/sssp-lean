import SSSP.Primitives.BucketConstruction
import SSSP.Model.OperationCounts

/-! Materialize partition members and internal arcs by scanning stored numeric
part identifiers. The partition is an input array, never an equivalence oracle.
The cost bounds apply to these actual scans and bucket writes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def readInternalPartArcs {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) :
    List (Fin m) → Comp (List (Fin k × Fin m))
  | [] => Comp.pure []
  | e :: rest =>
      Comp.bind (Comp.emit .arrayRead (src e)) fun u =>
      Comp.bind (Comp.emit .arrayRead (dst e)) fun v =>
      Comp.bind (Comp.emit .arrayRead (part u)) fun pu =>
      Comp.bind (Comp.emit .arrayRead (part v)) fun pv =>
      Comp.bind (Comp.emit .wordCmp (decide (pu = pv))) fun same =>
      Comp.bind (Comp.emit .wordCmp (decide (u ≠ v))) fun distinct =>
      Comp.bind (Comp.emit .branch (same && distinct)) fun take =>
      Comp.bind (readInternalPartArcs src dst part rest) fun tail =>
        if take then Comp.emitN .arrayWrite 3 ((pu,e) :: tail)
        else Comp.pure tail

@[simp] theorem readInternalPartArcs_val {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) :
    (readInternalPartArcs src dst part edges).val = edges.filterMap (fun e =>
      if part (src e) = part (dst e) ∧ src e ≠ dst e then some (part (src e),e) else none) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [readInternalPartArcs,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,List.filterMap_cons]
      by_cases hs : part (src e) = part (dst e) <;>
        by_cases hd : src e = dst e <;> simp [hs,hd]

theorem readInternalPartArcs_cost {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) :
    (readInternalPartArcs src dst part edges).cost ≤ 10 * edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [readInternalPartArcs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      cases ht : (decide (part (src e) = part (dst e)) && decide (src e ≠ dst e)) <;>
        simp only [ht,Bool.false_eq_true,↓reduceIte,Comp.emitN_cost,Comp.pure_cost,List.length_cons] <;> omega

@[simp] theorem readInternalPartArcs_operationCount {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m))
    (op : Op) (hr : op ≠ .arrayRead) (hw : op ≠ .arrayWrite)
    (hc : op ≠ .wordCmp) (hb : op ≠ .branch) :
    Comp.operationCount op (readInternalPartArcs src dst part edges) = 0 := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      simp only [readInternalPartArcs,Comp.operationCount_bind,
        Comp.operationCount_emit,hr,hw,hc,hb,↓reduceIte,Comp.emit_val,ih,Nat.zero_add]
      cases ht : (decide (part (src e) = part (dst e)) && decide (src e ≠ dst e)) <;>
        simp only [ht,Bool.false_eq_true,↓reduceIte,Comp.operationCount_emitN,
          Comp.operationCount_pure,hw,↓reduceIte]

theorem readInternalPartArcs_arithmetic {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (edges : List (Fin m)) :
    Comp.ArithmeticBound (readInternalPartArcs src dst part edges) 0 0 := by
  constructor <;> simp [Comp.additionCount,Comp.comparisonCount]

structure MaterializedPartition (n m k : ℕ) where
  vertices : Fin k → List (Fin n)
  arcs : Fin k → List (Fin m)

/-- Bucket every vertex once and every internal non-loop arc once. -/
noncomputable def materializePartition {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) :
    Comp (MaterializedPartition n m k) :=
  Comp.bind (buildBuckets part id (List.finRange n)) fun vertices =>
  Comp.bind (readInternalPartArcs src dst part (List.finRange m)) fun records =>
  Comp.bind (buildBuckets Prod.fst Prod.snd records) fun arcs =>
    Comp.pure ⟨vertices,arcs⟩

@[simp] theorem materializePartition_vertices {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (p : Fin k) :
    (materializePartition src dst part).val.vertices p =
      (List.finRange n).filter (fun v => decide (part v = p)) := by
  simp [materializePartition,Comp.bind_val',buildBuckets_val]

@[simp] theorem materializePartition_mem_vertices {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (p : Fin k) (v : Fin n) :
    v ∈ (materializePartition src dst part).val.vertices p ↔ part v = p := by
  simp [materializePartition_vertices]

theorem materializePartition_mem_arcs {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) (p : Fin k) (e : Fin m) :
    e ∈ (materializePartition src dst part).val.arcs p ↔
      part (src e) = p ∧ part (dst e) = p ∧ src e ≠ dst e := by
  simp only [materializePartition,Comp.bind_val',Comp.pure_val,buildBuckets_mem,
    readInternalPartArcs_val,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨⟨q,f⟩,⟨g,hg⟩,hq,hf⟩
    split_ifs at hg with hgok
    · cases hg
      cases hf
      exact ⟨hq,hgok.1 ▸ hq,hgok.2⟩
  · rintro ⟨hs,ht,hd⟩
    refine ⟨(p,e),⟨e,?_⟩,rfl,rfl⟩
    simp [hs,ht,hd]

 theorem internalPartArcBucket {n m k : ℕ} (src dst : Fin m → Fin n)
    (part : Fin n → Fin k) (edges : List (Fin m)) (p : Fin k) :
    (((edges.filterMap (fun e =>
      if part (src e) = part (dst e) ∧ src e ≠ dst e then some (part (src e),e) else none)).filter
      (fun record => decide (record.1 = p))).map Prod.snd) =
      edges.filter (fun e => decide (part (src e) = p ∧ part (dst e) = p ∧ src e ≠ dst e)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      by_cases hs : part (src e) = part (dst e) <;>
        by_cases hd : src e = dst e <;>
        by_cases hp : part (src e) = p <;>
        by_cases ht : part (dst e) = p <;>
        simp_all [List.filterMap_cons,List.filter_cons,List.map_cons]

 theorem materializePartition_arcs {n m k : ℕ} (src dst : Fin m → Fin n)
    (part : Fin n → Fin k) (p : Fin k) :
    (materializePartition src dst part).val.arcs p =
      (List.finRange m).filter
        (fun e => decide (part (src e) = p ∧ part (dst e) = p ∧ src e ≠ dst e)) := by
  simp only [materializePartition,Comp.bind_val',Comp.pure_val,buildBuckets_val,
    readInternalPartArcs_val]
  exact internalPartArcBucket src dst part (List.finRange m) p

theorem materializePartition_cost {n m k : ℕ}
    (src dst : Fin m → Fin n) (part : Fin n → Fin k) :
    (materializePartition src dst part).cost ≤ 2*k + 4*n + 14*m := by
  have hread := readInternalPartArcs_cost src dst part (List.finRange m)
  have hlen : (readInternalPartArcs src dst part (List.finRange m)).val.length ≤ m := by
    rw [readInternalPartArcs_val]
    exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n := m))
  simp only [List.length_finRange] at hread
  simp only [materializePartition,Comp.bind_cost',Comp.pure_cost,Comp.bind_val',
    buildBuckets_cost,List.length_finRange,Nat.add_zero]
  omega

end SSSP.Primitives
