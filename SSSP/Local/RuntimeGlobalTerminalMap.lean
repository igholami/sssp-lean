import SSSP.Local.RuntimeTinyJoinOrder

/-! Compute local global-terminal IDs in the packed-state address space.
Unaligned blocks use a read stored block-root ID; aligned blocks use the
returned tiny representative. Unused IDs need no dense renumbering. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
    (representative : RuntimeTinyRepresentativeArray p prelude)

 theorem runtimeTinyRepresentative_block (v : Fin computed.prepared.packing.arrays.inverse.size) :
    computed.prepared.partition.stateBlock (representative.val v)=computed.prepared.partition.stateBlock v := by
  let B := computed.prepared.partition.stateBlock v
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff v).mp rfl
  have hrep : representative.val v=(computed.trees B).block.embed
      ((prelude.components B).components.representative i) := by rw [←hi,representative.property]
  rw [hrep]
  exact ((computed.trees B).block.range_iff _).mpr ⟨_,rfl⟩

 theorem runtimeTinyRepresentative_idempotent (v : Fin computed.prepared.packing.arrays.inverse.size) :
    representative.val (representative.val v)=representative.val v := by
  let B := computed.prepared.partition.stateBlock v
  obtain ⟨i,hi⟩ := ((computed.trees B).block.range_iff v).mp rfl
  have hlocal : (prelude.components B).components.representative
      ((prelude.components B).components.representative i)=(prelude.components B).components.representative i :=
    ((prelude.components B).components.representatives_mem _).mp
      ((prelude.components B).components.representative_mem i)
  rw [←hi,representative.property,representative.property,hlocal]

noncomputable def runtimeGlobalTerminalSpec (v : Fin computed.prepared.packing.arrays.inverse.size) :
    Fin computed.prepared.packing.arrays.inverse.size :=
  match (prelude.cutoffs.2 (computed.prepared.partition.stateBlock v)).classID with
  | none =>(computed.trees (computed.prepared.partition.stateBlock v)).block.embed
      (computed.trees (computed.prepared.partition.stateBlock v)).block.root
  | some _ =>representative.val v

noncomputable def readRuntimeGlobalTerminal (v : Fin computed.prepared.packing.arrays.inverse.size) :
    Comp (Fin computed.prepared.packing.arrays.inverse.size) :=
  Comp.bind (Comp.emit .arrayRead (computed.prepared.partition.stateBlock v)) fun blockId =>
  Comp.bind (Comp.emit .arrayRead (prelude.cutoffs.2 blockId).classID) fun cutoffClass =>
  Comp.bind (Comp.emit .branch cutoffClass) fun selected =>
    match selected with
    | none =>Comp.bind (Comp.emit .arrayRead (computed.trees blockId).block.root) fun root =>
        Comp.bind (Comp.emit .arrayRead ((computed.trees blockId).block.embed root)) fun terminal =>
          Comp.emit .arrayWrite terminal
    | some _ =>Comp.bind (Comp.emit .arrayRead (representative.val v)) fun terminal =>
        Comp.emit .arrayWrite terminal

@[simp] theorem readRuntimeGlobalTerminal_val (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (readRuntimeGlobalTerminal p prelude representative v).val=runtimeGlobalTerminalSpec p prelude representative v := by
  simp only [readRuntimeGlobalTerminal,Comp.bind_val',Comp.emit_val,runtimeGlobalTerminalSpec]
  cases (prelude.cutoffs.2 (computed.prepared.partition.stateBlock v)).classID <;> rfl

 theorem readRuntimeGlobalTerminal_cost (v : Fin computed.prepared.packing.arrays.inverse.size) :
    (readRuntimeGlobalTerminal p prelude representative v).cost≤6 := by
  simp only [readRuntimeGlobalTerminal,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases (prelude.cutoffs.2 (computed.prepared.partition.stateBlock v)).classID <;>
    simp [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]

abbrev RuntimeGlobalTerminalArray :=
  {terminal : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size //
    ∀v,terminal v=runtimeGlobalTerminalSpec p prelude representative v}

noncomputable def buildRuntimeGlobalTerminalMap : Comp (RuntimeGlobalTerminalArray p prelude representative) :=
  let table := buildDependentTable (readRuntimeGlobalTerminal p prelude representative)
  {val:=⟨table.val,by intro v;rw [buildDependentTable_val,readRuntimeGlobalTerminal_val]⟩,
    trace:=table.trace}

 theorem buildRuntimeGlobalTerminalMap_cost :
    (buildRuntimeGlobalTerminalMap p prelude representative).cost≤8*computed.prepared.packing.arrays.inverse.size := by
  have h : ∀vertices : List (Fin computed.prepared.packing.arrays.inverse.size),
      (vertices.map (fun v =>(readRuntimeGlobalTerminal p prelude representative v).cost)).sum≤6*vertices.length := by
    intro vertices
    induction vertices with
    | nil =>rfl
    | cons v rest ih =>
      have hv := readRuntimeGlobalTerminal_cost p prelude representative v
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have hh := h (List.finRange computed.prepared.packing.arrays.inverse.size)
  simp only [List.length_finRange] at hh
  change (buildDependentTable _).cost≤_
  rw [buildDependentTable_cost]
  omega

 theorem runtimeGlobalTerminalSpec_block (v : Fin computed.prepared.packing.arrays.inverse.size) :
    computed.prepared.partition.stateBlock (runtimeGlobalTerminalSpec p prelude representative v)=
      computed.prepared.partition.stateBlock v := by
  unfold runtimeGlobalTerminalSpec
  split
  · exact ((computed.trees (computed.prepared.partition.stateBlock v)).block.range_iff _).mpr ⟨_,rfl⟩
  · exact runtimeTinyRepresentative_block p prelude representative v

 theorem runtimeGlobalTerminalSpec_unaligned (B : Fin computed.prepared.partition.size)
    (hclass : (prelude.cutoffs.2 B).classID=none)
    (v : Fin computed.prepared.packing.arrays.inverse.size) (hv : computed.prepared.partition.stateBlock v=B) :
    runtimeGlobalTerminalSpec p prelude representative v=(computed.trees B).block.embed (computed.trees B).block.root := by
  unfold runtimeGlobalTerminalSpec
  rw [hv,hclass]

 theorem runtimeGlobalTerminalSpec_aligned (B : Fin computed.prepared.partition.size)
    (i : Fin p.grid.grid.len) (hclass : (prelude.cutoffs.2 B).classID=some i)
    (v : Fin computed.prepared.packing.arrays.inverse.size) (hv : computed.prepared.partition.stateBlock v=B) :
    runtimeGlobalTerminalSpec p prelude representative v=representative.val v := by
  unfold runtimeGlobalTerminalSpec
  rw [hv,hclass]

 theorem runtimeGlobalTerminalSpec_tiny {u v : Fin computed.prepared.packing.arrays.inverse.size}
    (he : representative.val u=representative.val v) :
    runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v := by
  have hb : computed.prepared.partition.stateBlock u=computed.prepared.partition.stateBlock v :=
    (runtimeTinyRepresentative_block p prelude representative u).symm.trans
      ((congrArg computed.prepared.partition.stateBlock he).trans
        (runtimeTinyRepresentative_block p prelude representative v))
  unfold runtimeGlobalTerminalSpec
  rw [hb]
  cases (prelude.cutoffs.2 (computed.prepared.partition.stateBlock v)).classID <;> first | rfl | exact he

 theorem runtimeGlobalTerminalSpec_tiny_idempotent (v : Fin computed.prepared.packing.arrays.inverse.size) :
    runtimeGlobalTerminalSpec p prelude representative (representative.val v)=runtimeGlobalTerminalSpec p prelude representative v :=
  runtimeGlobalTerminalSpec_tiny p prelude representative (runtimeTinyRepresentative_idempotent p prelude representative v)

 theorem runtimeGlobalTerminalSpec_idempotent (v : Fin computed.prepared.packing.arrays.inverse.size) :
    runtimeGlobalTerminalSpec p prelude representative (runtimeGlobalTerminalSpec p prelude representative v)=
      runtimeGlobalTerminalSpec p prelude representative v := by
  let B := computed.prepared.partition.stateBlock v
  have hroot : computed.prepared.partition.stateBlock ((computed.trees B).block.embed (computed.trees B).block.root)=B :=
    ((computed.trees B).block.range_iff _).mpr ⟨_,rfl⟩
  cases hc : (prelude.cutoffs.2 B).classID with
  | none =>
    have hv := runtimeGlobalTerminalSpec_unaligned p prelude representative B hc v rfl
    rw [hv]
    exact runtimeGlobalTerminalSpec_unaligned p prelude representative B hc _ hroot
  | some i =>
    have hv := runtimeGlobalTerminalSpec_aligned p prelude representative B i hc v rfl
    rw [hv]
    rw [runtimeGlobalTerminalSpec_tiny_idempotent p prelude representative v,hv]

end SSSP.Local
