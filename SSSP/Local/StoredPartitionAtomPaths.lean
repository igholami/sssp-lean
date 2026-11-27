import SSSP.Local.StoredPartitionAtomProvider

/-! Actual arc-ID and endpoint embeddings lift restricted directed walks into
the materialized undirected part graph. All selections here are erased proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
namespace PartitionAtomInput
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ} {input : PartitionAtomInput D k}
namespace StoredPartGraph
variable {p : Fin k} (out : input.StoredPartGraph p)

theorem state_stateEquiv (v : {v : Fin D.N //input.part v=p}) :
    out.state (out.stateEquiv v)=v.val :=
  congrArg Subtype.val (out.stateEquiv.symm_apply_apply v)

theorem arc_lift (e : Fin D.M) (he : e∈input.arcs p) : ∃j : Fin out.graph.m,out.arc j=e := by
  have hm : e∈out.arcIDs.toList :=
    Eq.mpr (congrArg (fun xs : List (Fin D.M) => e∈xs) out.arcIDs_eq) he
  obtain ⟨i,hi,hget⟩ := List.getElem_of_mem hm
  have hiArray : i<out.arcIDs.size := by simpa only [Array.length_toList] using hi
  let j : Fin out.graph.m := ⟨i,by have hc := out.edge_count;omega⟩
  refine ⟨j,?_⟩
  have hget' : out.arcIDs[i]'hiArray=e := by simpa only [Array.getElem_toList] using hget
  exact hget'

theorem arc_step (e : Fin D.M) (he : e∈input.arcs p) {x y : Fin D.N}
    (hs : D.src e=x) (ht : D.dst e=y) (hx : input.part x=p) (hy : input.part y=p) :
    ∃j : Fin out.graph.m,out.graph.EdgeStep (out.stateEquiv ⟨x,hx⟩) (out.stateEquiv ⟨y,hy⟩) j ∧
      out.graph.w j=D.len e := by
  obtain ⟨j,hj⟩ := out.arc_lift e he
  have hu : out.graph.u j=out.stateEquiv ⟨x,hx⟩ := by
    apply out.state_injective
    rw [out.state_source,hj,out.state_stateEquiv]
    exact hs
  have hv : out.graph.v j=out.stateEquiv ⟨y,hy⟩ := by
    apply out.state_injective
    rw [out.state_target,hj,out.state_stateEquiv]
    exact ht
  exact ⟨j,Or.inl ⟨hu,hv⟩,(out.weight_eq j).trans (congrArg D.len hj)⟩

theorem dist_arc_le (e : Fin D.M) (he : e∈input.arcs p)
    (hs : input.part (D.src e)=p) (ht : input.part (D.dst e)=p) :
    out.graph.dist (out.stateEquiv ⟨D.src e,hs⟩) (out.stateEquiv ⟨D.dst e,ht⟩)≤(D.len e : WithTop ℝ) := by
  obtain ⟨j,hstep,hw⟩ := out.arc_step e he rfl rfl hs ht
  have h := out.graph.dist_le_walk (.cons j hstep (.nil _))
  simpa only [Multigraph.Walk.len,hw,add_zero] using h

theorem short_walk_of_reach (threshold : ℝ) (hpositive : 0<threshold)
    {x y : Fin D.N} (hx : input.part x=p) (hy : input.part y=p)
    (reach : StateDirReach D (fun e => e∈input.arcs p ∧ D.len e<threshold) x y) :
    ∃walk : out.graph.Walk (out.stateEquiv ⟨x,hx⟩) (out.stateEquiv ⟨y,hy⟩),walk.maxEdge<threshold := by
  have lift : ∀{a b : Fin D.N} (q : D.Walk a b) (ha : input.part a=p) (hb : input.part b=p),
      StateWalkAllArcs (fun e => e∈input.arcs p ∧ D.len e<threshold) q →
      ∃walk : out.graph.Walk (out.stateEquiv ⟨a,ha⟩) (out.stateEquiv ⟨b,hb⟩),walk.maxEdge<threshold := by
    intro a b q
    induction q with
    | nil a => intro ha hb _;exact ⟨.nil _,hpositive⟩
    | @cons a b c e hs ht rest ih =>
        intro ha hc hall
        have hb : input.part b=p := ht ▸ (input.arcs_sound p e hall.1.1).2.1
        obtain ⟨tail,htail⟩ := ih hb hc hall.2
        obtain ⟨j,hstep,hw⟩ := out.arc_step e hall.1.1 hs ht ha hb
        refine ⟨.cons j hstep tail,?_⟩
        rw [Multigraph.Walk.maxEdge,hw]
        exact max_lt hall.1.2 htail
  obtain ⟨q,hq⟩ := reach
  exact lift q hx hy hq

end StoredPartGraph

end PartitionAtomInput

theorem AtomThresholdCertificate.ofStateReach {phys : Multigraph} {D : StateGraph phys} {k : ℕ}
    (input : PartitionAtomInput D k) (cutoff : Fin k → ℝ)
    (positiveCutoff : ∀p,2≤(input.packing.inverse p).size → 0<cutoff p)
    (positiveArcs : ∀p,2≤(input.packing.inverse p).size → ∀e∈input.arcs p,0<D.len e)
    (reach : ∀p,2≤(input.packing.inverse p).size → ∀x y : Fin D.N,
      input.part x=p → input.part y=p →
        StateDirReach D (fun e => e∈input.arcs p ∧ D.len e<cutoff p) x y) :
    AtomThresholdCertificate input cutoff where
  cutoff_pos := positiveCutoff
  positive := positiveArcs
  paths := by
    intro p hp
    let data := (input.buildPartGraph p).val
    have actual : ∀x y : Fin data.graph.n,∃walk : data.graph.Walk x y,walk.maxEdge<cutoff p := by
      intro x y
      have hx := data.state_part x
      have hy := data.state_part y
      obtain ⟨walk,hw⟩ := data.short_walk_of_reach (cutoff p) (positiveCutoff p hp) hx hy
        (reach p hp (data.state x) (data.state y) hx hy)
      have heqx : data.stateEquiv ⟨data.state x,hx⟩=x := data.stateEquiv.apply_symm_apply x
      have heqy : data.stateEquiv ⟨data.state y,hy⟩=y := data.stateEquiv.apply_symm_apply y
      have transport : ∀{a b : Fin data.graph.n},a=x → b=y →
          (∃walk : data.graph.Walk a b,walk.maxEdge<cutoff p) →
          ∃walk : data.graph.Walk x y,walk.maxEdge<cutoff p := by
        intro a b ha hb
        cases ha
        cases hb
        exact fun h => h
      exact transport heqx heqy ⟨walk,hw⟩
    exact Eq.mp (congrArg (fun H : Multigraph => ∀x y : Fin H.n,∃walk : H.Walk x y,walk.maxEdge<cutoff p)
      data.graph_eq) actual

end SSSP.Local
