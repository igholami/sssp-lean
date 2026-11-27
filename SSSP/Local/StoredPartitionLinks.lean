import SSSP.Local.PartitionHierarchy

/-! Preserve the link list returned by an implemented arc scan. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Evaluation

noncomputable def PartitionHierarchy.withStoredLinks {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (links : List (PhysLink D)) (hlinks : links = PH.links) :
    PartitionHierarchy D :=
  {PH with links := links,children_connected := by rw [hlinks];exact PH.children_connected}

@[simp] theorem PartitionHierarchy.withStoredLinks_eq {phys : Multigraph} {D : StateGraph phys}
    (PH : PartitionHierarchy D) (links : List (PhysLink D)) (hlinks : links = PH.links) :
    PH.withStoredLinks links hlinks = PH := by
  subst links
  rfl

end SSSP.Local
