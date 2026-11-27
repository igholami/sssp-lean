import SSSP.Local.StoredPartitionAtomCounts
import SSSP.Local.StoredPartitionAtomPaths

/-! Assemble PartitionAtomData entirely from returned flags, cutoff scalars,
part/vertex/arc tables and executed atom MSTs. Completeness and disjointness
are erased proofs of the supplied actual records, not runtime selectors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

private theorem graph_dist_cast {G H : Multigraph} (h : G=H) (x y : Fin G.n) :
    G.dist x y=H.dist (Fin.cast (congrArg Multigraph.n h) x) (Fin.cast (congrArg Multigraph.n h) y) := by
  cases h
  rfl

namespace PartitionAtomInput
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ} {input : PartitionAtomInput D k}

namespace PreparedPartAtom
variable {cutoff : Fin k → ℝ} {p : Fin k} (out : input.PreparedPartAtom cutoff p)

 theorem internal_arc_le
    (complete : ∀e : Fin D.M,input.part (D.src e)=p → input.part (D.dst e)=p →
      D.src e≠D.dst e → e∈input.arcs p)
    (e : Fin D.M) (hs : input.part (D.src e)=p) (ht : input.part (D.dst e)=p) :
    out.atom.graph.toMultigraph.dist (out.vertexEquiv ⟨D.src e,hs⟩)
      (out.vertexEquiv ⟨D.dst e,ht⟩)≤(D.len e : WithTop ℝ) := by
  by_cases hne : D.src e≠D.dst e
  · rw [graph_dist_cast out.graph_eq]
    have hx : Fin.cast (congrArg Multigraph.n out.graph_eq) (out.vertexEquiv ⟨D.src e,hs⟩)=
        out.data.stateEquiv ⟨D.src e,hs⟩ := Fin.ext rfl
    have hy : Fin.cast (congrArg Multigraph.n out.graph_eq) (out.vertexEquiv ⟨D.dst e,ht⟩)=
        out.data.stateEquiv ⟨D.dst e,ht⟩ := Fin.ext rfl
    rw [hx,hy]
    exact out.data.dist_arc_le e (complete e hs ht hne) hs ht
  · have hsame : (⟨D.src e,hs⟩ : {v : Fin D.N //input.part v=p})=⟨D.dst e,ht⟩ :=
      Subtype.ext (not_ne_iff.mp hne)
    rw [congrArg out.vertexEquiv hsame,out.atom.graph.toMultigraph.dist_self]
    exact_mod_cast D.len_nonneg e

end PreparedPartAtom

namespace MaterializedAtomCache
variable {readCutoff : Fin k → Comp ℝ} (out : input.MaterializedAtomCache readCutoff)

 theorem singleton_unique (p : Fin k) (hp : out.flags p=false)
    (x y : Fin D.N) (hx : input.part x=p) (hy : input.part y=p) : x=y := by
  have hn : (input.packing.inverse p).size≤1 := by
    have hfalse : ¬2≤(input.packing.inverse p).size := by
      intro h
      have hflag : out.flags p=true := (out.flags_eq p).trans (decide_eq_true h)
      rw [hp] at hflag
      cases hflag
    omega
  have hid : input.identifier p x hx=input.identifier p y hy := by
    apply Fin.ext
    have hix := (input.identifier p x hx).isLt
    have hiy := (input.identifier p y hy).isLt
    omega
  have h := congrArg (fun v : Fin (input.packing.inverse p).size => (input.packing.inverse p)[v.val]) hid
  rw [input.identifier_inverse,input.identifier_inverse] at h
  exact h

noncomputable def toPartitionAtomData
    (complete : ∀p e,input.part (D.src e)=p → input.part (D.dst e)=p →
      D.src e≠D.dst e → e∈input.arcs p)
    (nodup : ∀p,(input.arcs p).Nodup) : PartitionAtomData D where
  numParts := k
  partOf := input.part
  partOf_surj := input.part_surj
  isAtom := out.flags
  singleton_unique := out.singleton_unique
  atomCutoff := fun p _ => out.cutoffs p
  atom := fun p hp => (out.prepared p hp).atom
  atomEquiv := fun p hp => (out.prepared p hp).vertexEquiv
  atom_proj_eq := fun p hp x => (out.prepared p hp).projection_vertexEquiv x
  atom_internal_arc_ge := fun p hp e hs ht => (out.prepared p hp).internal_arc_le (complete p) e hs ht
  atom_edges_sum_le := by
    calc
      (∑p : {p : Fin k //out.flags p=true},(out.prepared p.val p.property).atom.graph.m) =
          ∑p : {p : Fin k //out.flags p=true},(input.arcs p.val).length := by
        apply Finset.sum_congr rfl
        intro p _
        exact (out.prepared p.val p.property).m_eq
      _ ≤ ∑p : Fin k,(input.arcs p).length := by
        rw [←Finset.sum_subtype (p := fun p : Fin k => out.flags p=true)
          (Finset.univ.filter (fun p : Fin k => out.flags p=true)) (by simp)
          (fun p => (input.arcs p).length)]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ D.M := input.arcCount_sum_le nodup

end MaterializedAtomCache

noncomputable def buildPartitionAtomData (input : PartitionAtomInput D k) (readCutoff : Fin k → Comp ℝ)
    (certificate : AtomThresholdCertificate input (buildDependentTable readCutoff).val)
    (complete : ∀p e,input.part (D.src e)=p → input.part (D.dst e)=p →
      D.src e≠D.dst e → e∈input.arcs p)
    (nodup : ∀p,(input.arcs p).Nodup) : Comp (PartitionAtomData D) :=
  Comp.map (fun cache => cache.toPartitionAtomData complete nodup) (input.buildAtomCache readCutoff certificate)

 theorem buildPartitionAtomData_cost (input : PartitionAtomInput D k) (readCutoff : Fin k → Comp ℝ)
    (certificate : AtomThresholdCertificate input (buildDependentTable readCutoff).val)
    (complete : ∀p e,input.part (D.src e)=p → input.part (D.dst e)=p →
      D.src e≠D.dst e → e∈input.arcs p)
    (nodup : ∀p,(input.arcs p).Nodup) :
    ((input.buildPartitionAtomData readCutoff certificate complete nodup).cost : ℝ)≤
      ((buildDependentTable readCutoff).cost : ℝ)+2100*((D.M : ℝ)+(D.N : ℝ)*tau D.N) :=
  input.buildAtomCache_cost_state readCutoff certificate nodup

end PartitionAtomInput
end SSSP.Local
