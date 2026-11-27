import SSSP.Local.PartitionHierarchy

/-! Retain a returned numeric part table in an existing hierarchy certificate.
Only proofs and subtype membership witnesses are transported; the `partOf`
field is the supplied table. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Evaluation

noncomputable def PartitionHierarchy.withStoredPartMap {phys : Multigraph}
    {D : StateGraph phys} (PH : PartitionHierarchy D)
    (table : Fin D.N → Fin PH.numParts) (htable : table = PH.partOf) :
    PartitionHierarchy D :=
  let members : (p : Fin PH.numParts) → {x : Fin D.N // table x = p} ≃
      {x : Fin D.N // PH.partOf x = p} := fun p =>
    { toFun := fun x => ⟨x.val,by rw [←htable];exact x.property⟩
      invFun := fun x => ⟨x.val,by rw [htable];exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  { PH with
    partOf := table
    partOf_surj := by rw [htable];exact PH.partOf_surj
    singleton_unique := by rw [htable];exact PH.singleton_unique
    atomEquiv := fun p hp => (members p).trans (PH.atomEquiv p hp)
    atom_proj_eq := by
      intro p hp x
      exact PH.atom_proj_eq p hp (members p x)
    atom_internal_arc_ge := by
      intro p hp e hs hd
      exact PH.atom_internal_arc_ge p hp e
        (by rw [←htable];exact hs) (by rw [←htable];exact hd)
    root_acyclic := by rw [htable];exact PH.root_acyclic
    light_acyclic := by rw [htable];exact PH.light_acyclic
    children_connected := by rw [htable];exact PH.children_connected }

@[simp] theorem PartitionHierarchy.withStoredPartMap_partOf {phys : Multigraph}
    {D : StateGraph phys} (PH : PartitionHierarchy D)
    (table : Fin D.N → Fin PH.numParts) (htable : table = PH.partOf) :
    (PH.withStoredPartMap table htable).partOf = table := rfl

@[simp] theorem PartitionHierarchy.withStoredPartMap_eq {phys : Multigraph}
    {D : StateGraph phys} (PH : PartitionHierarchy D)
    (table : Fin D.N → Fin PH.numParts) (htable : table = PH.partOf) :
    PH.withStoredPartMap table htable = PH := by
  subst table
  rfl

end SSSP.Local
