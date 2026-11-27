import SSSP.Outer.OuterGlobalEvents

/-! Exact original records of the computed global event assembly, including
its materialized endpoint relabeling. Classification preserves weights and
coverage; the stored endpoint map contracts the computed global terminals. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {p : OuterGridPreparation D cert hmst} {n : ℕ} {index : AugState D cert hmst ≃ Fin n}
  {parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index}
  (terminals : OuterGlobalTerminals p index parts)

def relabelMergeRecord {a c : ℕ} (mapping : Fin a → Fin c) (record : WeightedMergeRecord a) :
    WeightedMergeRecord c := (mapping record.1,mapping record.2.1,record.2.2)

@[simp] theorem relabelOuterGlobalEvents_originals
    (mapping : Fin (n+G.n) → Fin (terminals.partition.size+G.n))
    (events : List (ClassifiedJoinRecord p.support.grid (n+G.n))) :
    (relabelOuterGlobalEvents terminals mapping events).val.map ClassifiedJoinRecord.original =
      (events.map ClassifiedJoinRecord.original).map (relabelMergeRecord mapping) := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
      simp only [relabelOuterGlobalEvents,Comp.bind_val',Comp.emit_val,List.map_cons,
        copyRelabeledClassifiedEvent_original,ih,relabelMergeRecord]

theorem buildOuterGlobalEvents_originals
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.map
      ClassifiedJoinRecord.original =
    (((List.finRange n).filterMap (outerActivationRecord index threshold) ++
      cuts.map (outerCorridorRecord (D := D) n)) ++
      (List.finRange (outerRadialParams D cert hmst).numBlocks).flatMap (fun B =>
        if p.inputs.aligned B then
          (terminals.trees B).selected.filterMap (outerBlockEventAbove p index B) else [])).map
      (relabelMergeRecord (outerTerminalEndpoint terminals)) := by
  have hmap : (buildOuterTerminalEndpointMap terminals).val=outerTerminalEndpoint terminals :=
    funext (buildOuterTerminalEndpointMap_val terminals)
  unfold buildOuterGlobalEvents
  simp only [Comp.bind_val',appendClassifiedEvents_val]
  rw [relabelOuterGlobalEvents_originals,hmap]
  simp only [List.map_append]
  rw [buildOuterActivationClasses_originals,buildOuterCorridorClasses_originals,
    buildOuterAlignedClasses_originals]

@[simp] theorem outerTerminalEndpoint_state (v : Fin n) :
    outerTerminalEndpoint terminals (Fin.castAdd G.n v)=
      Fin.castAdd G.n (terminals.stateTerminal v) := by
  simp only [outerTerminalEndpoint,Fin.val_castAdd,v.isLt,↓reduceDIte]

@[simp] theorem outerTerminalEndpoint_aux (v : Fin G.n) :
    outerTerminalEndpoint terminals (Fin.natAdd n v)=Fin.natAdd terminals.partition.size v := by
  have hv : ¬n+v.val<n := by omega
  simp only [outerTerminalEndpoint,Fin.val_natAdd,hv,↓reduceDIte,Nat.add_sub_cancel_left]

end SSSP.Outer
