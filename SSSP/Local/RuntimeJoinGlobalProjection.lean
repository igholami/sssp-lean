import SSSP.Local.RuntimeSelectedGlobalProjection

/-! Genuine join paths project to paths of the executed global records.
Actual runtime MSTs may differ from the paper's proof-only MST choice;
the proved threshold equivalence supplies the required replacement paths. -/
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
  (packing : PackedVertexData data.pivotVertices)
  (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
local notation "project" => runtimeJoinProjection packing (runtimeGlobalTerminalSpec p prelude representative)
local notation "records" => runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude representative)

 theorem runtimeTheta_project_connected (W : ℝ) (z : StateVertex (localRadialParams G T data.decomp))
    (pivot : {v : Fin (reducedGraph G T).n //v∈data.decomp.A})
    (howner : data.decomp.owner ((localRadialParams G T data.decomp).statePhys z)=pivot.val)
    (th : ℝ) (hth : theta (localRadialParams G T data.decomp) z=(th : WithTop ℝ)) (hw : th<W) :
    Relation.EqvGen (strictWeightedRecordEdge records W) (project (.inl z)) (project (.inr pivot)) := by
  have hp : pivot=localOwnerPivot G T data.decomp z := Subtype.ext howner.symm
  subst pivot
  exact Relation.EqvGen.rel _ _ ⟨th,runtimeGlobalTheta_mem p prelude representative packing cuts z th
    (by rw [computed.values.threshold_eq];exact hth),hw⟩

include hcuts in
 theorem runtimeCorridor_project_connected (W : ℝ)
    (u v : {v : Fin (reducedGraph G T).n //v∈data.decomp.A})
    (he : CorridorStep data.decomp (fun w =>w<W) u.val v.val) :
    Relation.EqvGen (strictWeightedRecordEdge records W) (project (.inr u)) (project (.inr v)) := by
  obtain ⟨e,hcut,hw,hor⟩ := he
  have h := Relation.EqvGen.rel _ _ (r := strictWeightedRecordEdge records W)
    ⟨(reducedGraph G T).w e,runtimeGlobalCorridor_mem p prelude representative packing cuts e ((hcuts e).mpr hcut),hw⟩
  rcases hor with ⟨hu,hv⟩|⟨hv,hu⟩
  · have hup : (⟨data.decomp.owner ((reducedGraph G T).u e),data.decomp.owner_mem_A _⟩ :
        {v : Fin (reducedGraph G T).n //v∈data.decomp.A})=u := Subtype.ext hu
    have hvp : (⟨data.decomp.owner ((reducedGraph G T).v e),data.decomp.owner_mem_A _⟩ :
        {v : Fin (reducedGraph G T).n //v∈data.decomp.A})=v := Subtype.ext hv
    simpa only [hup,hvp] using h
  · have hup : (⟨data.decomp.owner ((reducedGraph G T).u e),data.decomp.owner_mem_A _⟩ :
        {v : Fin (reducedGraph G T).n //v∈data.decomp.A})=v := Subtype.ext hv
    have hvp : (⟨data.decomp.owner ((reducedGraph G T).v e),data.decomp.owner_mem_A _⟩ :
        {v : Fin (reducedGraph G T).n //v∈data.decomp.A})=u := Subtype.ext hu
    simpa only [hup,hvp] using Relation.EqvGen.symm _ _ h

include hcuts in
 theorem runtimeJoinEdge_project_connected (t W : ℝ) (ht : t<W) (a b : JoinVertex G T data.decomp)
    (he : RuntimeJoinEdge G T data.decomp computed.prepared.packing.index computed.prepared.partition
      computed.prepared.arcs (fun B =>(computed.trees B).block) t a b) :
    Relation.EqvGen (strictWeightedRecordEdge records W) (project a) (project b) := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      obtain ⟨B,i,j,e,hem,hor,hu,hv,hw⟩ := he
      have hselected : e∈(computed.trees B).selected := by
        exact List.mem_toFinset.mp ((computed.trees B).selected_spec.symm ▸ hem)
      have h := runtimeSelected_project_connected p prelude representative packing cuts B e hselected W (hw.trans_lt ht)
      rcases hor with ⟨hui,hvj⟩|⟨hvi,huj⟩
      · simpa only [hui,hvj,hu,hv,runtimeJoinProjection,runtimeJoinIndex_state] using h
      · simpa only [hvi,huj,hu,hv,runtimeJoinProjection,runtimeJoinIndex_state] using Relation.EqvGen.symm _ _ h
    | inr pivot =>
      obtain ⟨howner,th,hth,hw⟩ := he
      exact runtimeTheta_project_connected p prelude representative packing cuts W x pivot howner th hth (hw.trans_lt ht)
  | inr pivot =>
    cases b with
    | inl y =>
      obtain ⟨howner,th,hth,hw⟩ := he
      exact Relation.EqvGen.symm _ _ (runtimeTheta_project_connected p prelude representative packing cuts
        W y pivot howner th hth (hw.trans_lt ht))
    | inr other =>
      obtain ⟨e,he,hw,hor⟩ := he
      exact runtimeCorridor_project_connected p prelude representative packing cuts hcuts W pivot other
        ⟨e,he,hw.trans_lt ht,hor⟩

include hcuts in
 theorem runtimeJoinPath_project_connected (t W : ℝ) (ht : t<W)
    {a b : JoinVertex G T data.decomp}
    (path : Relation.ReflTransGen (RuntimeJoinEdge G T data.decomp computed.prepared.packing.index
      computed.prepared.partition computed.prepared.arcs (fun B =>(computed.trees B).block) t) a b) :
    Relation.EqvGen (strictWeightedRecordEdge records W) (project a) (project b) := by
  induction path with
  | refl => exact Relation.EqvGen.refl _
  | tail hpath hedge ih =>
    exact Relation.EqvGen.trans _ _ _ ih
      (runtimeJoinEdge_project_connected p prelude representative packing cuts hcuts t W ht _ _ hedge)

end SSSP.Local
