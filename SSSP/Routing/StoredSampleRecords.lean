import SSSP.Routing.PermutationCache
import SSSP.Routing.StoredScalarInputs
import SSSP.Routing.PivotGraph

/-! Sampling retains the selected original edge IDs, endpoints and real
weights. Subsequent record algorithms can read weights without a pair-to-edge
choice function. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

structure SampledEdgeRecord (G : PivotGraph) where
  original : Fin G.M
  source : Fin G.t
  target : Fin G.t
  weight : ℝ

noncomputable def sampledEdgeSpec (G : PivotGraph) (input : Array (Fin G.M))
    (permutation : Equiv.Perm (Fin input.size)) (i : Fin input.size) : SampledEdgeRecord G :=
  let e := input[(permutation i).val]
  ⟨e,G.u e,G.v e,G.a e⟩

noncomputable def readSampledEdgeRecord (G : PivotGraph) (input : Array (Fin G.M))
    (permutation : Equiv.Perm (Fin input.size)) (i : Fin input.size) : Comp (SampledEdgeRecord G) :=
  let shuffled := Comp.emit .arrayRead (permutation i)
  let original := Comp.emit .arrayRead input[shuffled.val.val]
  let fields := Comp.emitN .arrayRead 3 (G.u original.val,G.v original.val,G.a original.val)
  let stored := Comp.emitN .arrayWrite 4
    (⟨original.val,fields.val.1,fields.val.2.1,fields.val.2.2⟩ : SampledEdgeRecord G)
  ⟨stored.val,shuffled.trace++original.trace++fields.trace++stored.trace⟩

@[simp] theorem readSampledEdgeRecord_val (G : PivotGraph) (input : Array (Fin G.M))
    (permutation : Equiv.Perm (Fin input.size)) (i : Fin input.size) :
    (readSampledEdgeRecord G input permutation i).val=sampledEdgeSpec G input permutation i := rfl

@[simp] theorem readSampledEdgeRecord_cost (G : PivotGraph) (input : Array (Fin G.M))
    (permutation : Equiv.Perm (Fin input.size)) (i : Fin input.size) :
    (readSampledEdgeRecord G input permutation i).cost=9 := rfl

noncomputable def readSampleRecordList (G : PivotGraph) (input : Array (Fin G.M))
    (permutation : Equiv.Perm (Fin input.size)) : List (Fin input.size)  →  Comp (List (SampledEdgeRecord G))
  | [] =>Comp.emit .arrayWrite []
  | i::rest =>Comp.bind (readSampleRecordList G input permutation rest) fun records =>
    Comp.bind (readSampledEdgeRecord G input permutation i) fun edge =>
      Comp.emit .arrayWrite (edge::records)

@[simp] theorem readSampleRecordList_val (G : PivotGraph) (input : Array (Fin G.M))
    (permutation : Equiv.Perm (Fin input.size)) (indices : List (Fin input.size)) :
    (readSampleRecordList G input permutation indices).val=indices.map (sampledEdgeSpec G input permutation) := by
  induction indices with
  | nil =>rfl
  | cons i rest ih =>simp only [readSampleRecordList,Comp.bind_val',Comp.emit_val,readSampledEdgeRecord_val,ih,List.map_cons]

 theorem readSampleRecordList_cost (G : PivotGraph) (input : Array (Fin G.M))
    (permutation : Equiv.Perm (Fin input.size)) (indices : List (Fin input.size)) :
    (readSampleRecordList G input permutation indices).cost=10*indices.length+1 := by
  induction indices with
  | nil =>rfl
  | cons i rest ih =>
    simp only [readSampleRecordList,Comp.bind_cost',readSampledEdgeRecord_cost,Comp.emit_cost,ih,List.length_cons]
    omega

noncomputable def copySampleInput {α : Type} : List α  →  Array α  →  Comp (Array α)
  | [],out =>Comp.pure out
  | value::rest,out =>Comp.bind (Comp.emit .arrayRead value) fun actual =>
    Comp.bind (Comp.emit .arrayWrite (out.push actual)) fun next =>copySampleInput rest next

 theorem copySampleInput_val {α : Type} (values : List α) (out : Array α) :
    (copySampleInput values out).val.toList=out.toList++values := by
  induction values generalizing out with
  | nil =>simp [copySampleInput]
  | cons value rest ih =>simp [copySampleInput,Comp.bind_val',Comp.emit_val,ih,List.append_assoc]

 theorem copySampleInput_cost {α : Type} (values : List α) (out : Array α) :
    (copySampleInput values out).cost=2*values.length := by
  induction values generalizing out with
  | nil =>rfl
  | cons value rest ih =>simp only [copySampleInput,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons];omega

/-- Edge input is a scalar identifier array. Its storage comes from a fixed
reservation and indexed writes, never an amortized native push. -/
noncomputable def buildSampleInput {n : ℕ} (values : List (Fin n)) :
    Comp {out : Array (Fin n) //out.toList=values} :=
  copyStoredScalarInput (.index n) values

@[simp] theorem buildSampleInput_cost {n : ℕ} (values : List (Fin n)) :
    (buildSampleInput values).cost≤16*values.length+17 :=
  copyStoredScalarInput_cost (.index n) values

structure StoredSampleRecords (G : PivotGraph) (edges : List (Fin G.M)) (k : ℕ) where
  input : Array (Fin G.M)
  input_eq : input.toList=edges
  permutation : Equiv.Perm (Fin input.size)
  range : k ≤ input.size
  records : List (SampledEdgeRecord G)
  records_eq : records=((List.finRange k).map (Fin.castLE range)).map (sampledEdgeSpec G input permutation)

noncomputable def buildStoredSampleRecords (G : PivotGraph) (edges : List (Fin G.M))
    (input : {out : Array (Fin G.M) //out.toList=edges})
    (permutation : Equiv.Perm (Fin input.val.size)) (k : ℕ) (range : k ≤ input.val.size) :
    Comp (StoredSampleRecords G edges k) :=
  let run := readSampleRecordList G input.val permutation ((List.finRange k).map (Fin.castLE range))
  ⟨⟨input.val,input.property,permutation,range,run.val,readSampleRecordList_val _ _ _ _⟩,run.trace⟩

 theorem buildStoredSampleRecords_cost (G : PivotGraph) (edges : List (Fin G.M))
    (input : {out : Array (Fin G.M) //out.toList=edges})
    (permutation : Equiv.Perm (Fin input.val.size)) (k : ℕ) (range : k ≤ input.val.size) :
    (buildStoredSampleRecords G edges input permutation k range).cost=10*k+1 := by
  change (readSampleRecordList G input.val permutation ((List.finRange k).map (Fin.castLE range))).cost=_
  rw [readSampleRecordList_cost,List.length_map,List.length_finRange]

noncomputable def sampleStoredRecords (G : PivotGraph) (edges : List (Fin G.M)) (k : ℕ) (range : k ≤ edges.length) :
    LVComp (StoredSampleRecords G edges k) :=
  LVComp.seq (LVComp.ofComp (buildSampleInput edges)) fun input =>
    LVComp.seq (uniformPermutationCache input.val.size) fun permutation =>
      LVComp.ofComp (buildStoredSampleRecords G edges input permutation k (by
        have h : input.val.size=edges.length := by simpa only [Array.length_toList] using congrArg List.length input.property
        omega))

 theorem StoredSampleRecords.length {G : PivotGraph} {edges : List (Fin G.M)} {k : ℕ}
    (out : StoredSampleRecords G edges k) : out.records.length=k := by
  rw [out.records_eq,List.length_map,List.length_map,List.length_finRange]

 theorem sampleStoredRecords_expectedCost (G : PivotGraph) (edges : List (Fin G.M))
    (k : ℕ) (range : k ≤ edges.length) :
    LVComp.expectedCost (sampleStoredRecords G edges k range) ≤ 70*(edges.length : ENNReal)+18 := by
  unfold sampleStoredRecords
  have sourceCost : LVComp.expectedCost (LVComp.ofComp (buildSampleInput edges)) ≤ 
      16*(edges.length : ENNReal)+17 := by
    rw [LVComp.ofComp_expectedCost]
    exact_mod_cast buildSampleInput_cost edges
  have tail : ∀input : {out : Array (Fin G.M) //out.toList=edges},
      LVComp.expectedCost
        (LVComp.seq (uniformPermutationCache input.val.size) fun permutation =>
          LVComp.ofComp (buildStoredSampleRecords G edges input permutation k (by
            have h : input.val.size=edges.length := by simpa only [Array.length_toList] using congrArg List.length input.property
            omega))) ≤ 44*(edges.length : ENNReal)+(10*(k : ENNReal)+1) := by
    intro input
    apply LVComp.seq_expectedCost_le _ _ (fun _=>True) (44*(edges.length : ENNReal)) (10*(k : ENNReal)+1)
      (fun _ _=>trivial)
    · have h : input.val.size=edges.length := by simpa only [Array.length_toList] using congrArg List.length input.property
      simpa only [h] using uniformPermutationCache_expectedCost input.val.size
    · intro permutation hp
      rw [LVComp.ofComp_expectedCost,buildStoredSampleRecords_cost]
      push_cast
      exact le_refl _
  have h := LVComp.seq_expectedCost_le _ _ (fun _=>True) _ _ (LVComp.ofComp_alwaysCorrect _ _ trivial)
    sourceCost (fun input _=>tail input)
  refine h.trans ?_
  have hk : (k : ENNReal) ≤ (edges.length : ENNReal) := by exact_mod_cast range
  calc
    _  ≤  (16*(edges.length : ENNReal)+17)+(44*(edges.length : ENNReal)+(10*(edges.length : ENNReal)+1)) := by gcongr
    _ = _ := by ring
end SSSP.Routing
