import SSSP.Local.RuntimeActiveJoinFibers
import SSSP.Primitives.ActiveProjectionConnectivity

/-! Lift strict paths in the actually contracted global record graph. The
per-record witness is supplied by the concrete θ/corridor/aligned stream
specification; fibers are proved from the implemented local algorithms. -/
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

 theorem runtimeGlobalProjection_lift_join (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    (records : List (WeightedMergeRecord (computed.prepared.packing.arrays.inverse.size+packing.inverse.size)))
    (edge : ∀x y,strictWeightedRecordEdge records W x y →∃a b,
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) a=x ∧
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) b=y ∧
      runtimeJoinActive p prelude W a ∧runtimeJoinActive p prelude W b ∧
      Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W)) a b)
    (u v : JoinVertex G T data.decomp)
    (hne : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) u≠
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) v)
    (path : Relation.EqvGen (strictWeightedRecordEdge records W)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) u)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) v)) :
    runtimeJoinActive p prelude W u ∧runtimeJoinActive p prelude W v ∧
      Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W)) u v := by
  let R := Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W))
  have symmetric : ∀a b,R a b →R b a := by
    intro a b h
    induction h with
    | refl =>exact .refl
    | tail hab hbc ih =>exact Relation.ReflTransGen.head (joinEdge_symm G T data.decomp hbc) ih
  have lifted := active_projection_lift
    (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative))
    (runtimeJoinActive p prelude W) R (strictWeightedRecordEdge records W) symmetric
    (fun a b ha he =>by
      have hf := runtimeJoinActive_fiber p prelude out representative packing hmst hlarge W hW ha he
      exact ⟨hf.1,Relation.ReflTransGen.single hf.2⟩) edge hne path
  refine ⟨lifted.1,lifted.2.1,?_⟩
  have hflat : ∀a b,Relation.ReflTransGen R a b →R a b := by
    intro a b h
    induction h with
    | refl =>exact .refl
    | tail hab hbc ih =>exact ih.trans hbc
  exact hflat _ _ lifted.2.2

 theorem runtimeGlobalProjection_lift (out : RuntimeTinyJoinEvents p prelude)
    (representative : RuntimeTinyRepresentativeArray p prelude)
    (packing : PackedVertexData data.pivotVertices) (hmst : T.IsMST)
    (hlarge : 2*(L G.n)^4<G.n) (W : ℝ) (hW : 0<W)
    (records : List (WeightedMergeRecord (computed.prepared.packing.arrays.inverse.size+packing.inverse.size)))
    (edge : ∀x y,strictWeightedRecordEdge records W x y →∃a b,
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) a=x ∧
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) b=y ∧
      runtimeJoinActive p prelude W a ∧runtimeJoinActive p prelude W b ∧
      Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W)) a b)
    (u v : StateVertex (localRadialParams G T data.decomp))
    (hne : runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index u)≠
      runtimeGlobalTerminalSpec p prelude representative (computed.prepared.packing.index v))
    (path : Relation.EqvGen (strictWeightedRecordEdge records W)
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl u))
      (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl v))) :
    runtimeJoinActive p prelude W (.inl u) ∧runtimeJoinActive p prelude W (.inl v) ∧
      JoinConnected G T data.decomp (fun w =>w<W) u v := by
  let R := Relation.ReflTransGen (JoinEdge G T data.decomp (fun w =>w<W))
  have symmetric : ∀a b,R a b →R b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail hab hbc ih =>
      exact Relation.ReflTransGen.head (joinEdge_symm G T data.decomp hbc) ih
  have hproj : runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl u)≠
      runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative) (.inl v) := by
    intro he
    exact hne ((runtimeJoinProjection_state_eq_iff packing
      (runtimeGlobalTerminalSpec p prelude representative) u v).mp he)
  have lifted := active_projection_lift
    (runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative))
    (runtimeJoinActive p prelude W) R (strictWeightedRecordEdge records W) symmetric
    (fun a b ha he => by
      have hf := runtimeJoinActive_fiber p prelude out representative packing hmst hlarge W hW ha he
      exact ⟨hf.1,Relation.ReflTransGen.single hf.2⟩)
    edge hproj path
  refine ⟨lifted.1,lifted.2.1,?_⟩
  have hflat : ∀a b,Relation.ReflTransGen R a b →R a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail hab hbc ih => exact ih.trans hbc
  exact hflat _ _ lifted.2.2

end SSSP.Local
