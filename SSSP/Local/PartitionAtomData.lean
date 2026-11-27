import SSSP.Local.PartitionHierarchy

/-! Part/atom data independent of every hierarchy-node, parent and rank field.
This record lets an actual forest replace the semantic laminar construction
while retaining the computed atom graph, projection and cutoff data. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Evaluation

structure PartitionAtomData {phys : Multigraph} (D : StateGraph phys) where
  numParts : ℕ
  partOf : Fin D.N → Fin numParts
  partOf_surj : Function.Surjective partOf
  isAtom : Fin numParts → Bool
  singleton_unique : ∀p,isAtom p=false → ∀x y,partOf x=p → partOf y=p → x=y
  atomCutoff : (p : Fin numParts) → isAtom p=true → ℝ
  atom : (p : Fin numParts) → (hp : isAtom p=true) → ReplaceableAtom phys (atomCutoff p hp)
  atomEquiv : (p : Fin numParts) → (hp : isAtom p=true) →
    {x : Fin D.N //partOf x=p} ≃ Fin (atom p hp).graph.n
  atom_proj_eq : ∀ (p : Fin numParts) (hp : isAtom p=true)
    (x : {x : Fin D.N //partOf x=p}),D.proj x.val=(atom p hp).proj (atomEquiv p hp x)
  atom_internal_arc_ge : ∀ (p : Fin numParts) (hp : isAtom p=true) (e : Fin D.M)
    (hs : partOf (D.src e)=p) (hd : partOf (D.dst e)=p),
    (atom p hp).graph.toMultigraph.dist (atomEquiv p hp ⟨D.src e,hs⟩)
      (atomEquiv p hp ⟨D.dst e,hd⟩) ≤ (D.len e : WithTop ℝ)
  atom_edges_sum_le : (∑p : {p : Fin numParts //isAtom p=true},(atom p.val p.property).graph.m)≤D.M

def PartitionHierarchy.atomData {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) : PartitionAtomData D where
  numParts := PH.numParts
  partOf := PH.partOf
  partOf_surj := PH.partOf_surj
  isAtom := PH.isAtom
  singleton_unique := PH.singleton_unique
  atomCutoff := PH.atomCutoff
  atom := PH.atom
  atomEquiv := PH.atomEquiv
  atom_proj_eq := PH.atom_proj_eq
  atom_internal_arc_ge := PH.atom_internal_arc_ge
  atom_edges_sum_le := PH.atom_edges_sum_le

end SSSP.Local
