import SSSP.Local.RuntimeJoinPacking

/-! Pure views of the actual materialized state-terminal contraction. Auxiliary
pivot identifiers remain distinct and cannot collide with a state fiber. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

@[simp] theorem runtimeJoinEndpoint_state {n a : ℕ} (terminal : Fin n→Fin n) (s : Fin n) :
    runtimeJoinEndpoint (a := a) terminal (Fin.castAdd a s)=Fin.castAdd a (terminal s) := by
  simp only [runtimeJoinEndpoint,Fin.val_castAdd,s.isLt,↓reduceDIte]

@[simp] theorem runtimeJoinEndpoint_pivot {n a : ℕ} (terminal : Fin n→Fin n) (v : Fin a) :
    runtimeJoinEndpoint terminal (Fin.natAdd n v)=Fin.natAdd n v := by
  simp only [runtimeJoinEndpoint,Fin.val_natAdd,not_lt.mpr (Nat.le_add_right n v.val),↓reduceDIte]

variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (packing : PackedVertexData data.pivotVertices)
    (terminal : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size)

noncomputable def runtimeJoinProjection (v : JoinVertex G T data.decomp) :=
  runtimeJoinEndpoint terminal (runtimeJoinIndex (computed := computed) packing v)

@[simp] theorem runtimeJoinProjection_state (s : StateVertex (localRadialParams G T data.decomp)) :
    runtimeJoinProjection packing terminal (.inl s)=
      Fin.castAdd packing.inverse.size (terminal (computed.prepared.packing.index s)) := by
  simp only [runtimeJoinProjection,runtimeJoinIndex_state,runtimeJoinEndpoint_state]

@[simp] theorem runtimeJoinProjection_pivot (v : {v : Fin (reducedGraph G T).n //v∈data.decomp.A}) :
    runtimeJoinProjection (computed := computed) packing terminal (.inr v)=
      runtimeJoinIndex (computed := computed) packing (.inr v) := by
  simp only [runtimeJoinProjection,runtimeJoinIndex_pivot,runtimeJoinEndpoint_pivot]

 theorem runtimeJoinProjection_state_eq_iff (s t : StateVertex (localRadialParams G T data.decomp)) :
    runtimeJoinProjection packing terminal (.inl s)=runtimeJoinProjection packing terminal (.inl t) ↔
      terminal (computed.prepared.packing.index s)=terminal (computed.prepared.packing.index t) := by
  rw [runtimeJoinProjection_state,runtimeJoinProjection_state]
  constructor
  · intro he;exact Fin.ext (congrArg (fun v : Fin
      (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) =>v.val) he)
  · exact congrArg (Fin.castAdd packing.inverse.size)

 theorem runtimeJoinProjection_pivot_injective : Function.Injective
    (fun v : {v : Fin (reducedGraph G T).n //v∈data.decomp.A} =>
      runtimeJoinProjection (computed := computed) packing terminal (.inr v)) := by
  intro u v he
  simp only [runtimeJoinProjection_pivot] at he
  exact Sum.inr.inj ((runtimeJoinIndex (computed := computed) packing).injective he)

 theorem runtimeJoinProjection_state_ne_pivot (s : StateVertex (localRadialParams G T data.decomp))
    (v : {v : Fin (reducedGraph G T).n //v∈data.decomp.A}) :
    runtimeJoinProjection packing terminal (.inl s)≠runtimeJoinProjection packing terminal (.inr v) := by
  rw [runtimeJoinProjection_state,runtimeJoinProjection_pivot,runtimeJoinIndex_pivot]
  intro he
  have hv := congrArg (fun v : Fin
    (computed.prepared.packing.arrays.inverse.size+packing.inverse.size) =>v.val) he
  simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
  have hs := (terminal (computed.prepared.packing.index s)).isLt
  omega

end SSSP.Local
