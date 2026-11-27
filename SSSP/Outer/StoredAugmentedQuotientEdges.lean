import SSSP.Outer.StoredAugmentedBlockPartition
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data) (partition : StoredAugmentedBlockPartition data)

structure StoredBlockQuotientEdge (blocks arcs : ℕ) where
  source : Fin blocks
  target : Fin blocks
  original : Fin arcs

noncomputable def storedAugmentedQuotientEdgeSpec (e : Fin network.arcs.size) :
    Option (StoredBlockQuotientEdge partition.size network.arcs.size) :=
  if network.arcs[e.val].kind.isMacro then none else
    let src:=partition.stateBlock network.arcs[e.val].source
    let dst:=partition.stateBlock network.arcs[e.val].target
    if src≠dst then some ⟨src,dst,e⟩ else none

/-- Every output endpoint is read from the computed state-to-block cache.
The source arc pointer is retained for later propagation provenance. -/
noncomputable def readStoredAugmentedQuotientEdge (e : Fin network.arcs.size) :
    Comp (Option (StoredBlockQuotientEdge partition.size network.arcs.size)) :=
  Comp.bind (Comp.emit .arrayRead network.arcs[e.val].kind) fun kind=>
  Comp.bind (Comp.emitN .wordCmp 2 kind.isMacro) fun macroFlag=>
  Comp.bind (Comp.emit .branch macroFlag) fun macroFlag=>
    if macroFlag then Comp.pure none else
      Comp.bind (Comp.emitN .arrayRead 2 (network.arcs[e.val].source,network.arcs[e.val].target)) fun ends=>
      Comp.bind (Comp.emitN .arrayRead 2 (partition.stateBlock ends.1,partition.stateBlock ends.2)) fun blocks=>
      Comp.bind (Comp.emit .wordCmp (decide (blocks.1≠blocks.2))) fun different=>
      Comp.bind (Comp.emit .branch different) fun different=>
        if different then Comp.emitN .arrayWrite 3 (some ⟨blocks.1,blocks.2,e⟩) else Comp.pure none

@[simp] theorem readStoredAugmentedQuotientEdge_val (e : Fin network.arcs.size) :
    (readStoredAugmentedQuotientEdge network partition e).val=storedAugmentedQuotientEdgeSpec network partition e := by
  simp only [readStoredAugmentedQuotientEdge,storedAugmentedQuotientEdgeSpec,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
  cases network.arcs[e.val].kind.isMacro <;>
    by_cases he:partition.stateBlock network.arcs[e.val].source=partition.stateBlock network.arcs[e.val].target <;> simp [he]

 theorem readStoredAugmentedQuotientEdge_cost (e : Fin network.arcs.size) :
    (readStoredAugmentedQuotientEdge network partition e).cost≤13 := by
  simp only [readStoredAugmentedQuotientEdge,Comp.bind_cost',Comp.emit_val,Comp.emit_cost,Comp.emitN_val,Comp.emitN_cost]
  cases network.arcs[e.val].kind.isMacro <;>
    by_cases he:partition.stateBlock network.arcs[e.val].source=partition.stateBlock network.arcs[e.val].target <;>
      simp [he,Comp.bind_cost',Comp.emit_val,Comp.emit_cost,Comp.emitN_val,Comp.emitN_cost,Comp.pure_cost]

noncomputable def scanStoredAugmentedQuotientEdges :
    List (Fin network.arcs.size)→Comp (List (StoredBlockQuotientEdge partition.size network.arcs.size))
  | []=>Comp.pure []
  | e::rest=>Comp.bind (readStoredAugmentedQuotientEdge network partition e) fun out=>
      Comp.bind (Comp.emit .branch out) fun out=>
      Comp.bind (scanStoredAugmentedQuotientEdges rest) fun tail=>
        match out with
        | none=>Comp.pure tail
        | some record=>Comp.emit .arrayWrite (record::tail)

@[simp] theorem scanStoredAugmentedQuotientEdges_val (edges : List (Fin network.arcs.size)) :
    (scanStoredAugmentedQuotientEdges network partition edges).val=edges.filterMap (storedAugmentedQuotientEdgeSpec network partition) := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
    simp only [scanStoredAugmentedQuotientEdges,Comp.bind_val',Comp.emit_val,readStoredAugmentedQuotientEdge_val,
      List.filterMap_cons,ih]
    cases storedAugmentedQuotientEdgeSpec network partition e <;> rfl

 theorem scanStoredAugmentedQuotientEdges_cost (edges : List (Fin network.arcs.size)) :
    (scanStoredAugmentedQuotientEdges network partition edges).cost≤15*edges.length := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
    have he:=readStoredAugmentedQuotientEdge_cost network partition e
    simp only [scanStoredAugmentedQuotientEdges,Comp.bind_cost',Comp.emit_val,Comp.emit_cost]
    cases h:(readStoredAugmentedQuotientEdge network partition e).val <;>
      simp only [h,Comp.pure_cost,Comp.emit_cost,List.length_cons] <;> omega

 theorem storedAugmentedQuotientEdgeSpec_some (e : Fin network.arcs.size)
    (record : StoredBlockQuotientEdge partition.size network.arcs.size) :
    storedAugmentedQuotientEdgeSpec network partition e=some record ↔
      network.arcs[e.val].kind.isMacro=false ∧record.source=partition.stateBlock network.arcs[e.val].source ∧
      record.target=partition.stateBlock network.arcs[e.val].target ∧record.original=e ∧record.source≠record.target := by
  constructor
  · intro h
    unfold storedAugmentedQuotientEdgeSpec at h
    split at h
    · cases h
    · rename_i hmacro
      have hmacroFalse : network.arcs[e.val].kind.isMacro = false := by
        cases hflag : network.arcs[e.val].kind.isMacro <;> simp_all
      dsimp only at h
      split at h
      · rename_i hne
        have heq := Option.some.inj h
        have hs := congrArg StoredBlockQuotientEdge.source heq
        have ht := congrArg StoredBlockQuotientEdge.target heq
        have ho := congrArg StoredBlockQuotientEdge.original heq
        refine ⟨hmacroFalse, hs.symm, ht.symm, ho.symm, ?_⟩
        exact fun h => hne (hs.trans (h.trans ht.symm))
      · cases h
  · rintro ⟨hmacro, hs, ht, ho, hne⟩
    have hneq : partition.stateBlock network.arcs[e.val].source ≠
        partition.stateBlock network.arcs[e.val].target :=
      fun h => hne (hs.trans (h.trans ht.symm))
    unfold storedAugmentedQuotientEdgeSpec
    rw [hmacro]
    simp only [Bool.false_eq_true, ↓reduceIte, if_pos hneq]
    cases record with
    | mk src dst original =>
      simp only [StoredBlockQuotientEdge.mk.injEq, Option.some.injEq]
      exact ⟨hs.symm, ht.symm, ho.symm⟩
end SSSP.Outer
