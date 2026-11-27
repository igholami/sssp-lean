import SSSP.Routing.StoredSampleRecords
import SSSP.Routing.BandQuotients
import SSSP.Routing.StoredSamplingParameters

/-! Band assignment consumes retained endpoint/weight records. The anchor count
is an explicit word, rather than a traversal of the reversed anchor list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure StoredSampleBands (G : PivotGraph) where
  anchors : List ℝ
  assigned : List (ℕ × SampledEdgeRecord G)

noncomputable def StoredSampleBands.projection {G : PivotGraph}
    (out : StoredSampleBands G) : BandPartition G.t :=
  ⟨out.anchors,out.assigned.map fun e =>(e.1,e.2.source,e.2.target)⟩

noncomputable def scanStoredSampleBands (G : PivotGraph) (exponent : ℕ) :
    List (SampledEdgeRecord G) → Option (ℕ × ℝ) → ℕ →
      List ℝ → List (ℕ × SampledEdgeRecord G) → Comp (StoredSampleBands G)
  | [],_,_,anchors,assigned =>
    Comp.emitN .arrayRead (anchors.length+assigned.length)
      ⟨anchors.reverse,assigned.reverse⟩
  | record::rest,current,count,anchors,assigned =>
    Comp.bind (Comp.emitN .arrayRead 3 (record.source,record.target,record.weight)) fun fields =>
      match current with
      | none =>Comp.bind (Comp.doubleReal exponent fields.2.2) fun upper =>
        Comp.bind (Comp.emitN .arrayWrite 3
          (some (count,upper),count+1,fields.2.2::anchors,(count,record)::assigned)) fun next =>
          scanStoredSampleBands G exponent rest next.1 next.2.1 next.2.2.1 next.2.2.2
      | some (index,upper) =>Comp.bind (Comp.realLt fields.2.2 upper) fun fits =>
        if fits then
          Comp.bind (Comp.emit .arrayWrite ((index,record)::assigned)) fun next =>
            scanStoredSampleBands G exponent rest current count anchors next
        else Comp.bind (Comp.doubleReal exponent fields.2.2) fun nextUpper =>
          Comp.bind (Comp.emitN .arrayWrite 3
            (some (count,nextUpper),count+1,fields.2.2::anchors,(count,record)::assigned)) fun next =>
            scanStoredSampleBands G exponent rest next.1 next.2.1 next.2.2.1 next.2.2.2

noncomputable def partitionStoredSampleBands (G : PivotGraph)
    (records : List (SampledEdgeRecord G)) : Comp (StoredSampleBands G) :=
  Comp.bind (buildStoredTExponent G.t) fun exponent =>
    scanStoredSampleBands G exponent.val records none 0 [] []

 theorem scanStoredSampleBands_reference (G : PivotGraph) (exponent : ℕ)
    (weight : Sym2 (Fin G.t) → ℝ) (records : List (SampledEdgeRecord G))
    (current : Option (ℕ × ℝ)) (anchors : List ℝ)
    (assigned : List (ℕ × SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=weight s(record.source,record.target)) :
    (scanStoredSampleBands G exponent records current anchors.length anchors assigned).val.projection=
      (assignBandsAux weight exponent (records.map fun e =>(e.source,e.target)) current anchors
        (assigned.map fun e =>(e.1,e.2.source,e.2.target))).val := by
  induction records generalizing current anchors assigned with
  | nil =>simp [scanStoredSampleBands,assignBandsAux,StoredSampleBands.projection]
  | cons record rest ih =>
    have hw := correct record (by simp)
    have hr : ∀record∈rest,record.weight=weight s(record.source,record.target) :=
      fun r h =>correct r (List.mem_cons_of_mem _ h)
    cases current with
    | none =>
      simp only [scanStoredSampleBands,Comp.bind_val',Comp.emitN_val,Comp.doubleReal_val,
        assignBandsAux,List.map_cons,hw]
      simpa only [List.length_cons,List.map_cons] using ih (some (anchors.length,(2:ℝ)^exponent*weight s(record.source,record.target)))
        (weight s(record.source,record.target)::anchors) ((anchors.length,record)::assigned) hr
    | some current =>
      rcases current with ⟨index,upper⟩
      simp only [scanStoredSampleBands,Comp.bind_val',Comp.emitN_val,Comp.realLt,Comp.emit_val,
        assignBandsAux,List.map_cons,hw]
      split_ifs with h
      · simpa only [Comp.bind_val',Comp.emit_val,List.map_cons] using
          ih (some (index,upper)) anchors ((index,record)::assigned) hr
      · simpa only [Comp.bind_val',Comp.emitN_val,Comp.doubleReal_val,List.length_cons,List.map_cons] using
          ih (some (anchors.length,(2:ℝ)^exponent*weight s(record.source,record.target)))
            (weight s(record.source,record.target)::anchors) ((anchors.length,record)::assigned) hr

 theorem partitionStoredSampleBands_reference (G : PivotGraph) (S : SampleGraph G.t)
    (records : List (SampledEdgeRecord G))
    (correct : ∀record∈records,record.weight=S.w s(record.source,record.target)) :
    (partitionStoredSampleBands G records).val.projection=
      (partitionBands S (records.map fun e =>(e.source,e.target))).val := by
  simpa only [partitionStoredSampleBands,Comp.bind_val',buildStoredTExponent_val,partitionBands,List.map_nil,List.length_nil] using
    scanStoredSampleBands_reference G (Nat.clog 2 (4*G.t)) S.w records none [] [] correct

 theorem scanStoredSampleBands_cost (G : PivotGraph) (exponent : ℕ)
    (records : List (SampledEdgeRecord G)) (current : Option (ℕ × ℝ))
    (count : ℕ) (anchors : List ℝ) (assigned : List (ℕ × SampledEdgeRecord G)) :
    (scanStoredSampleBands G exponent records current count anchors assigned).cost≤
      (5*exponent+11)*records.length+anchors.length+assigned.length := by
  induction records generalizing current count anchors assigned with
  | nil =>simp [scanStoredSampleBands]
  | cons record rest ih =>
    cases current with
    | none =>
      simp only [scanStoredSampleBands,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,
        Comp.doubleReal_val,Comp.doubleReal_cost]
      have h := ih (some (count,(2:ℝ)^exponent*record.weight)) (count+1)
        (record.weight::anchors) ((count,record)::assigned)
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Comp.emit_cost] at h ⊢
      omega
    | some current =>
      rcases current with ⟨index,upper⟩
      simp only [scanStoredSampleBands,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,
        Comp.realLt,Comp.emit_val,Comp.realLt_cost]
      split_ifs
      · simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
        have h := ih (some (index,upper)) count anchors ((index,record)::assigned)
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Comp.emit_cost] at h ⊢
        omega
      · simp only [Comp.bind_cost',Comp.doubleReal_cost,Comp.doubleReal_val,
          Comp.emitN_cost,Comp.emitN_val]
        have h := ih (some (count,(2:ℝ)^exponent*record.weight)) (count+1)
          (record.weight::anchors) ((count,record)::assigned)
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Comp.emit_cost] at h ⊢
        omega

 theorem partitionStoredSampleBands_cost (G : PivotGraph)
    (records : List (SampledEdgeRecord G)) :
    (partitionStoredSampleBands G records).cost≤(5*Nat.clog 2 (4*G.t)+11)*records.length+
      (8*Nat.clog 2 (4*G.t)+5) := by
  simp only [partitionStoredSampleBands,Comp.bind_cost',buildStoredTExponent_val]
  have scan :=scanStoredSampleBands_cost G (Nat.clog 2 (4*G.t)) records none 0 [] []
  have setup :=buildStoredTExponent_cost G.t
  simp only [List.length_nil,Nat.add_zero] at scan
  omega

 theorem scanStoredSampleBands_records (G : PivotGraph) (exponent : ℕ)
    (records : List (SampledEdgeRecord G)) (current : Option (ℕ × ℝ))
    (count : ℕ) (anchors : List ℝ) (assigned : List (ℕ × SampledEdgeRecord G)) :
    ((scanStoredSampleBands G exponent records current count anchors assigned).val.assigned.map Prod.snd)=
      assigned.reverse.map Prod.snd++records := by
  induction records generalizing current count anchors assigned with
  | nil =>simp [scanStoredSampleBands]
  | cons record rest ih =>
    cases current with
    | none =>
      simp only [scanStoredSampleBands,Comp.bind_val',Comp.emitN_val,Comp.doubleReal_val]
      simpa [List.reverse_cons,List.map_append,List.append_assoc] using
        ih (some (count,(2:ℝ)^exponent*record.weight)) (count+1)
          (record.weight::anchors) ((count,record)::assigned)
    | some current =>
      rcases current with ⟨index,upper⟩
      simp only [scanStoredSampleBands,Comp.bind_val',Comp.emitN_val,Comp.realLt,Comp.emit_val]
      by_cases h : record.weight<upper
      · simpa [h,Comp.bind_val',List.reverse_cons,List.map_append,List.append_assoc] using
          ih (some (index,upper)) count anchors ((index,record)::assigned)
      · simpa [h,Comp.bind_val',Comp.doubleReal_val,List.reverse_cons,List.map_append,List.append_assoc] using
          ih (some (count,(2:ℝ)^exponent*record.weight)) (count+1)
            (record.weight::anchors) ((count,record)::assigned)

 theorem partitionStoredSampleBands_records (G : PivotGraph) (records : List (SampledEdgeRecord G)) :
    ((partitionStoredSampleBands G records).val.assigned.map Prod.snd)=records := by
  simpa only [partitionStoredSampleBands,Comp.bind_val',buildStoredTExponent_val,List.reverse_nil,List.map_nil,List.nil_append] using
    scanStoredSampleBands_records G (Nat.clog 2 (4*G.t)) records none 0 [] []

end SSSP.Routing
