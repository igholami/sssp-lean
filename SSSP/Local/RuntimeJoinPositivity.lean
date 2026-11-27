import SSSP.Local.RuntimeJoinRecordConstruction

/-! Every actual local join event has positive physical weight; zero heights
in the raw reconstruction are leaves or unused event slots. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

 theorem theta_coe_positive {G : PosGraph} (P : RadialParams G) (z : StateVertex P)
    (value : ℝ) (ht : theta P z=(value:WithTop ℝ)) : 0<value := by
  have hi : I_star P z≤(value:WithTop ℝ) := by rw [← ht]; exact le_max_left _ _
  cases hs : I_star P z with
  | top => simp only [hs,WithTop.top_le_iff,WithTop.coe_ne_top] at hi
  | coe d =>
    obtain ⟨e,h,q,_,_,hw⟩ := I_star_attained P hs
    have hd : G.w e≤d := by rw [← hw]; exact le_max_left _ _
    have hv : d≤value := WithTop.coe_le_coe.mp (hs ▸ hi)
    exact lt_of_lt_of_le (lt_of_lt_of_le (G.w_pos e) hd) hv

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))
  {n : ℕ} (index : StateVertex (localRadialParams G T D) ≃ Fin n)
  (partition : RuntimeBlockPartition (localRadialParams G T D) index)
  (arcs : List (RadialArcRecord (localRadialParams G T D)))
  (ha : ∀x y kind,(x,y,kind)∈arcs ↔ (localRadialParams G T D).HasArc x y kind)
  (blocks : ∀B : Fin partition.size, EmbeddedTreeBlock (radialMacroFreeGraph (localRadialParams G T D) index arcs)
    (fun v=>partition.stateBlock v=B))

include ha in
 theorem runtimeJoinEdge_positive (W : ℝ) (a b : JoinVertex G T D)
    (h : RuntimeJoinEdge G T D index partition arcs blocks W a b) : 0<W := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      obtain ⟨e,_,hw⟩ := runtimeTreeStep_intrastate (localRadialParams G T D) index partition arcs ha blocks h
      exact lt_of_lt_of_le ((reducedGraph G T).w_pos e) hw
    | inr p =>
      obtain ⟨_,value,hvalue,hw⟩ := h
      exact lt_of_lt_of_le (theta_coe_positive _ x value hvalue) hw
  | inr p =>
    cases b with
    | inl x =>
      obtain ⟨_,value,hvalue,hw⟩ := h
      exact lt_of_lt_of_le (theta_coe_positive _ x value hvalue) hw
    | inr q =>
      obtain ⟨e,_,hw,_⟩ := h
      exact lt_of_lt_of_le ((reducedGraph G T).w_pos e) hw

include ha in
 theorem runtimeJoinRecords_positive {k : ℕ} (joinIndex : JoinVertex G T D ≃ Fin k)
    (bundle : Comp ((∀B,RuntimeSelectedTreeBlock (localRadialParams G T D) index partition arcs B) ×
      LocalPropagationTables (localRadialParams G T D)))
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀z,z∈states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges) :
    ∀r∈(buildRuntimeJoinRecords G T D index partition arcs joinIndex bundle states cuts).val,0<r.2.2 := by
  rintro ⟨u,v,w⟩ hr
  have hedge : StoredJoinEdge G T D joinIndex
      (buildRuntimeJoinRecords G T D index partition arcs joinIndex bundle states cuts).val
      (fun value=>value≤w) (joinIndex.symm u) (joinIndex.symm v) :=
    ⟨w,Or.inl (by simpa only [joinIndex.apply_symm_apply] using hr),le_rfl⟩
  have hj := (buildRuntimeJoinRecords_exact G T D index partition arcs joinIndex bundle states hs cuts hc
    w (joinIndex.symm u) (joinIndex.symm v)).mp hedge
  exact runtimeJoinEdge_positive G T D index partition arcs ha (fun B=>(bundle.val.1 B).block)
    w _ _ hj

end SSSP.Local
