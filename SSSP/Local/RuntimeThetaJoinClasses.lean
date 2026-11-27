import SSSP.Local.RuntimeThetaClassificationCost
import SSSP.Local.WindowClassifiedEvents
import SSSP.Local.LocalJoinEvents

/-! Materialize classified state-to-owner join events from the actual returned
threshold and retained-name classification tables. The original real weight and
both endpoints are copied into each event; its class and rounded lower weight
come from the bounded support-window algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

noncomputable def copyRuntimeThetaJoinClass (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (v : Fin computed.prepared.packing.arrays.inverse.size) (classification : RuntimeThetaClass p v) :
    Comp {out : Option (ClassifiedJoinRecord p.grid.grid k) //
      out.map ClassifiedJoinRecord.original =
        thetaJoinRecord G T data.decomp index computed.values.threshold (computed.prepared.packing.index.symm v)} := by
  let state:=computed.prepared.packing.index.symm v
  let threshold:=Comp.emit .arrayRead (computed.values.threshold state)
  let classRead:=Comp.emit .arrayRead classification.classID
  let branch:=Comp.emit .branch classRead.val
  let scalarBranch:=Comp.emit .branch threshold.val
  let run : Comp {out : Option (ClassifiedJoinRecord p.grid.grid k) //
      out.map ClassifiedJoinRecord.original =
        thetaJoinRecord G T data.decomp index computed.values.threshold state} :=
    match hc : branch.val with
    | none =>by
      have hc' : classification.classID=none :=hc
      have hp:=classification.present
      rw [hc'] at hp
      have ht : computed.values.threshold state=⊤ := by
        have he : theta (localRadialParams G T data.decomp) state=⊤ := by
          by_contra hn
          simp only [state] at hn
          simp only [hn,ne_eq,not_false_eq_true,decide_true,Option.isSome_none] at hp
          cases hp
        rw [computed.values.threshold_eq]
        exact he
      exact Comp.pure ⟨none,by simp [thetaJoinRecord,ht]⟩
    | some id =>by
      have hc' : classification.classID=some id :=hc
      match hs : scalarBranch.val with
      | ⊤ =>
        have hb:=classification.bounds id hc'
        have ht : computed.values.threshold state=⊤ :=hs
        have he : theta (localRadialParams G T data.decomp) state=⊤ :=by
          rw [←computed.values.threshold_eq]
          exact ht
        rw [he] at hb
        exact False.elim (by simpa using hb.2)
      | (w : ℝ) =>
        have ht : computed.values.threshold state=(w : WithTop ℝ) :=hs
        have he : theta (localRadialParams G T data.decomp) state=(w : WithTop ℝ) :=by
          rw [←computed.values.threshold_eq]
          exact ht
        have hb:=classification.bounds id hc'
        rw [he] at hb
        let source:=Comp.emit .arrayRead (index (.inl state))
        let target:=Comp.emit .arrayRead (index (.inr (localOwnerPivot G T data.decomp state)))
        let weight:=Comp.emit .realCopy w
        let lower:=Comp.emit .arrayRead (p.grid.grid.base id)
        let stored:=Comp.emitN .arrayWrite 5 (source.val,target.val,weight.val,id,lower.val)
        let record : ClassifiedJoinRecord p.grid.grid k := {
          original:=(stored.val.1,stored.val.2.1,stored.val.2.2.1)
          classID:=stored.val.2.2.2.1
          lower:=stored.val.2.2.2.2
          lower_eq:=rfl
          lower_le:=by exact_mod_cast hb.1
          upper_lt:=by exact_mod_cast hb.2 }
        exact {
          val:=⟨some record,by simp [thetaJoinRecord,ht,record,stored,source,target,weight,Comp.emitN_val,Comp.emit_val]⟩
          trace:=source.trace++target.trace++weight.trace++lower.trace++stored.trace }
  exact {val:=run.val,trace:=threshold.trace++classRead.trace++branch.trace++scalarBranch.trace++run.trace}

theorem copyRuntimeThetaJoinClass_cost (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (v : Fin computed.prepared.packing.arrays.inverse.size) (classification : RuntimeThetaClass p v) :
    (copyRuntimeThetaJoinClass p index v classification).cost ≤ 13 := by
  unfold copyRuntimeThetaJoinClass
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · change 4 ≤ 13
    decide
  · split
    · contradiction
    · simp only [List.length_append,Comp.emitN,List.length_replicate,List.length_cons,List.length_nil]
      omega

noncomputable def classifyRuntimeThetaJoin (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (v : Fin computed.prepared.packing.arrays.inverse.size) :=
  Comp.bind (classifyRuntimeTheta p hmst hlarge v) (copyRuntimeThetaJoinClass p index v)

theorem classifyRuntimeThetaJoin_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (classifyRuntimeThetaJoin p hmst hlarge index v).cost ≤
      43+32*(Nat.clog 2 (26*L G.n+2)+1) := by
  have hc:=classifyRuntimeTheta_cost p hmst hlarge v
  have hr:=copyRuntimeThetaJoinClass_cost p index v (classifyRuntimeTheta p hmst hlarge v).val
  simp only [classifyRuntimeThetaJoin,Comp.bind_cost']
  omega


noncomputable def buildRuntimeThetaJoinClasses (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k) :
    List (Fin computed.prepared.packing.arrays.inverse.size) →
      Comp (List (ClassifiedJoinRecord p.grid.grid k))
  | [] =>Comp.pure []
  | v::rest =>Comp.bind (classifyRuntimeThetaJoin p hmst hlarge index v) fun head =>
      Comp.bind (buildRuntimeThetaJoinClasses p hmst hlarge index rest) fun tail =>
        match head.val with
        | none =>Comp.pure tail
        | some event =>Comp.emit .arrayWrite (event::tail)

theorem buildRuntimeThetaJoinClasses_originals (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (states : List (Fin computed.prepared.packing.arrays.inverse.size)) :
    (buildRuntimeThetaJoinClasses p hmst hlarge index states).val.map ClassifiedJoinRecord.original =
      states.filterMap (fun v =>thetaJoinRecord G T data.decomp index computed.values.threshold
        (computed.prepared.packing.index.symm v)) := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    have hp :=(classifyRuntimeThetaJoin p hmst hlarge index v).val.property
    simp only [buildRuntimeThetaJoinClasses,Comp.bind_val',List.filterMap_cons]
    cases he :(classifyRuntimeThetaJoin p hmst hlarge index v).val.val with
    | none =>
      rw [he] at hp
      simp only [Option.map_none] at hp
      simp only [hp.symm,Comp.pure_val,ih]
    | some event =>
      rw [he] at hp
      simp only [Option.map_some] at hp
      simp only [hp.symm,Comp.emit_val,List.map_cons,ih]

theorem buildRuntimeThetaJoinClasses_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (states : List (Fin computed.prepared.packing.arrays.inverse.size)) :
    (buildRuntimeThetaJoinClasses p hmst hlarge index states).cost ≤
      (44+32*(Nat.clog 2 (26*L G.n+2)+1))*states.length := by
  induction states with
  | nil =>rfl
  | cons v rest ih =>
    have hc:=classifyRuntimeThetaJoin_cost p hmst hlarge index v
    simp only [buildRuntimeThetaJoinClasses,Comp.bind_cost',List.length_cons]
    split <;> simp only [Comp.pure_cost,Comp.emit_cost] <;> nlinarith

theorem buildRuntimeThetaJoinClasses_length (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (states : List (Fin computed.prepared.packing.arrays.inverse.size)) :
    (buildRuntimeThetaJoinClasses p hmst hlarge index states).val.length ≤ states.length := by
  have he:=congrArg List.length (buildRuntimeThetaJoinClasses_originals p hmst hlarge index states)
  rw [List.length_map] at he
  rw [he]
  exact List.length_filterMap_le _ _


theorem buildRuntimeThetaJoinClasses_matches_thetaRecords (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (states : List (Fin computed.prepared.packing.arrays.inverse.size)) :
    (buildRuntimeThetaJoinClasses p hmst hlarge index states).val.map ClassifiedJoinRecord.original =
      (buildThetaJoinRecords G T data.decomp index computed.values.threshold
        (states.map computed.prepared.packing.index.symm)).val := by
  rw [buildThetaJoinRecords_val,List.filterMap_map]
  exact buildRuntimeThetaJoinClasses_originals p hmst hlarge index states

theorem buildRuntimeThetaJoinClasses_cost_all (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k) :
    (buildRuntimeThetaJoinClasses p hmst hlarge index
      (List.finRange computed.prepared.packing.arrays.inverse.size)).cost ≤
      4*(44+32*(Nat.clog 2 (26*L G.n+2)+1))*G.n := by
  have hc:=buildRuntimeThetaJoinClasses_cost p hmst hlarge index
    (List.finRange computed.prepared.packing.arrays.inverse.size)
  rw [List.length_finRange] at hc
  have hn : computed.prepared.packing.arrays.inverse.size≤4*G.n :=by
    have he:=Fintype.card_congr computed.prepared.packing.index
    simp only [Fintype.card_fin] at he
    rw [←he]
    exact (localRadialParams G T data.decomp).card_stateVertex_le
  nlinarith

end SSSP.Local
