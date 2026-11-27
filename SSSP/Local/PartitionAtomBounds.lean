import SSSP.Local.PartitionHierarchy

/-! Disjoint atom vertex sets bound every implementation-level per-atom pass. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Evaluation
open scoped Classical

 theorem PartitionHierarchy.atom_vertices_sum_le {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) :
    (∑p : {p : Fin PH.numParts // PH.isAtom p = true}, (PH.atom p.val p.property).graph.n) ≤ D.N := by
  let vertices := Sigma fun p : {p : Fin PH.numParts // PH.isAtom p = true} =>
    Fin (PH.atom p.val p.property).graph.n
  let unpack : vertices → Fin D.N := fun x =>
    ((PH.atomEquiv x.1.val x.1.property).symm x.2).val
  have hinj : Function.Injective unpack := by
    rintro ⟨p,u⟩ ⟨q,v⟩ he
    have hp := ((PH.atomEquiv p.val p.property).symm u).property
    have hq := ((PH.atomEquiv q.val q.property).symm v).property
    have he' : ((PH.atomEquiv p.val p.property).symm u).val =
        ((PH.atomEquiv q.val q.property).symm v).val := he
    have hpq : p.val = q.val := hp.symm.trans ((congrArg PH.partOf he').trans hq)
    have hpq' : p = q := Subtype.ext hpq
    subst q
    have huv : u = v := (PH.atomEquiv p.val p.property).symm.injective (Subtype.ext he')
    subst v
    rfl
  have h := Fintype.card_le_of_injective unpack hinj
  simpa only [vertices,Fintype.card_sigma,Fintype.card_fin] using h

end SSSP.Local
