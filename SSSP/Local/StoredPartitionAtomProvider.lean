import SSSP.Local.StoredPartitionAtomGraphConstruction
import SSSP.Local.PartitionAtomData
import SSSP.Primitives.MSTThreshold

/-! Execute MSTs on actual materialized atom graphs. Erased threshold-walk
certificates establish connectedness and shortness of the returned MST; they
supply no graph, tree, identifiers or operation budget to the implementation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
attribute [local irreducible] PartitionAtomInput.buildPartGraph buildMST

structure AtomThresholdCertificate {phys : Multigraph} {D : StateGraph phys} {k : ℕ}
    (input : PartitionAtomInput D k) (cutoff : Fin k → ℝ) : Prop where
  cutoff_pos : ∀p,2≤(input.packing.inverse p).size → 0<cutoff p
  positive : ∀p,2≤(input.packing.inverse p).size → ∀e∈input.arcs p,0<D.len e
  paths : ∀p,2≤(input.packing.inverse p).size → ∀x y : Fin (input.graphSpec p).n,
    ∃walk : (input.graphSpec p).Walk x y,walk.maxEdge<cutoff p

namespace PartitionAtomInput
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ} (input : PartitionAtomInput D k)

namespace StoredPartGraph
variable {input} {p : Fin k} (out : input.StoredPartGraph p)

theorem n_eq : out.graph.n=(input.packing.inverse p).size := congrArg Multigraph.n out.graph_eq
theorem m_eq : out.graph.m=(input.arcs p).length := congrArg Multigraph.m out.graph_eq

theorem arc_mem (e : Fin out.graph.m) : out.arc e∈input.arcs p := by
  have hi : e.val<out.arcIDs.size := by have hh := e.isLt;have hc := out.edge_count;omega
  have hm : out.arcIDs.toList[e.val]'(by simpa only [Array.length_toList] using hi)∈out.arcIDs.toList :=
    List.getElem_mem _
  simp only [Array.getElem_toList] at hm
  have hm' : out.arc e∈out.arcIDs.toList := hm
  exact Eq.mp (congrArg (fun xs : List (Fin D.M) => out.arc e∈xs) out.arcIDs_eq) hm'

noncomputable def toPosGraph {cutoff : Fin k → ℝ} (certificate : AtomThresholdCertificate input cutoff)
    (hp : 2≤(input.packing.inverse p).size) : PosGraph where
  toMultigraph := out.graph
  n_pos := by have hn := out.n_eq;omega
  w_pos := by
    intro e
    rw [out.weight_eq]
    exact certificate.positive p hp (out.arc e) (out.arc_mem e)
  connected := by
    have hc : ∀x y : Fin (input.graphSpec p).n,(input.graphSpec p).Reachable x y := by
      intro x y
      obtain ⟨walk,_⟩ := certificate.paths p hp x y
      exact ⟨walk⟩
    exact Eq.mpr (congrArg (fun H : Multigraph => ∀x y : Fin H.n,H.Reachable x y) out.graph_eq) hc

theorem short_walks {cutoff : Fin k → ℝ} (certificate : AtomThresholdCertificate input cutoff)
    (hp : 2≤(input.packing.inverse p).size) :
    ∀x y : Fin out.graph.n,∃walk : out.graph.Walk x y,walk.maxEdge<cutoff p :=
  Eq.mpr (congrArg (fun H : Multigraph => ∀x y : Fin H.n,∃walk : H.Walk x y,walk.maxEdge<cutoff p)
    out.graph_eq) (certificate.paths p hp)

end StoredPartGraph

structure PreparedPartAtom (cutoff : Fin k → ℝ) (p : Fin k) where
  data : input.StoredPartGraph p
  atom : ReplaceableAtom phys (cutoff p)
  graph_eq : atom.graph.toMultigraph=data.graph
  projection_eq : ∀v,atom.proj v=data.projection (Fin.cast (congrArg Multigraph.n graph_eq) v)

noncomputable def buildPartAtom (cutoff : Fin k → ℝ) (certificate : AtomThresholdCertificate input cutoff)
    (p : Fin k) (hp : 2≤(input.packing.inverse p).size) : Comp (input.PreparedPartAtom cutoff p) :=
  Comp.bind (input.buildPartGraph p) fun data =>
    let graph := data.toPosGraph certificate hp
    let tree := buildMST graph.toMultigraph graph.connected graph.n_pos
    let short := mst_edges_lt_of_short_walks tree.val
      (buildMST_isMST graph.toMultigraph graph.connected graph.n_pos) (cutoff p) (data.short_walks certificate hp)
    { val := {
        data := data
        atom := {
          c_pos := certificate.cutoff_pos p hp
          graph := graph
          proj := data.projection
          edge_feasible := data.edge_feasible
          spanTree := tree.val
          spanTree_lt_two_c := fun e he => (short e he).trans (by linarith [certificate.cutoff_pos p hp]) }
        graph_eq := rfl
        projection_eq := fun _ => rfl }
      trace := tree.trace }

 theorem buildPartAtom_cost (cutoff : Fin k → ℝ) (certificate : AtomThresholdCertificate input cutoff)
    (p : Fin k) (hp : 2≤(input.packing.inverse p).size) :
    ((input.buildPartAtom cutoff certificate p hp).cost : ℝ) ≤
      2050*(((input.arcs p).length : ℝ)+(input.packing.inverse p).size*tau (input.packing.inverse p).size) := by
  let data := (input.buildPartGraph p).val
  let graph := data.toPosGraph certificate hp
  have hg := input.buildPartGraph_cost p
  have ht := buildMST_cost graph.toMultigraph graph.connected graph.n_pos
  change ((buildMST graph.toMultigraph graph.connected graph.n_pos).cost : ℝ)≤
    2000*((data.graph.m : ℝ)+(data.graph.n : ℝ)*tau data.graph.n) at ht
  rw [data.n_eq,data.m_eq] at ht
  have hgR : ((input.buildPartGraph p).cost : ℝ)≤
      6*((input.packing.inverse p).size : ℝ)+22*((input.arcs p).length : ℝ) := by exact_mod_cast hg
  unfold buildPartAtom
  rw [Comp.bind_cost',Nat.cast_add]
  change ((input.buildPartGraph p).cost : ℝ)+
    ((buildMST graph.toMultigraph graph.connected graph.n_pos).cost : ℝ)≤_
  have hn0 : (0:ℝ)≤(input.packing.inverse p).size := Nat.cast_nonneg _
  have hm0 : (0:ℝ)≤(input.arcs p).length := Nat.cast_nonneg _
  have hτ := mul_le_mul_of_nonneg_left (tau_ge_two (input.packing.inverse p).size) hn0
  nlinarith

namespace PreparedPartAtom
variable {input} {cutoff : Fin k → ℝ} {p : Fin k} (out : input.PreparedPartAtom cutoff p)

theorem n_eq : out.atom.graph.n=(input.packing.inverse p).size :=
  (congrArg Multigraph.n out.graph_eq).trans out.data.n_eq

theorem m_eq : out.atom.graph.m=(input.arcs p).length :=
  (congrArg Multigraph.m out.graph_eq).trans out.data.m_eq

noncomputable def vertexEquiv : {v : Fin D.N //input.part v=p} ≃ Fin out.atom.graph.n :=
  out.data.stateEquiv.trans (finCongr (congrArg Multigraph.n out.graph_eq)).symm

theorem projection_vertexEquiv (v : {v : Fin D.N //input.part v=p}) :
    D.proj v.val=out.atom.proj (out.vertexEquiv v) := by
  rw [out.projection_eq]
  have hcast : Fin.cast (congrArg Multigraph.n out.graph_eq) (out.vertexEquiv v)=out.data.stateEquiv v :=
    Fin.ext rfl
  rw [hcast,out.data.projection_state]
  have hs := congrArg Subtype.val (out.data.stateEquiv.symm_apply_apply v)
  rw [out.data.stateEquiv_symm_val] at hs
  rw [hs]

end PreparedPartAtom
end PartitionAtomInput
end SSSP.Local
