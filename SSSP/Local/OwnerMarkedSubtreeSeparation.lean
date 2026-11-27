import SSSP.Local.OwnerMarkedSubtreeCount

/-! A parent-edge cut has marks on both sides exactly when its stored child
count is positive and strictly smaller than the stored root count. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph}

 theorem markedSubtreeCount_root (T : SpanningTree G) (root : Fin G.n) (marks : Fin G.n→Bool) :
    markedSubtreeCount (rootedOfTree T root) marks root=(Finset.univ.filter fun u=>marks u=true).card :=by
  classical
  have whole : (rootedOfTree T root).descSet root=Finset.univ :=by
    ext u
    simp only [RootedTree.descSet,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact rootedOfTree_isAncestor_root T root u
  unfold markedSubtreeCount
  rw [whole]

 theorem markedSubtreeCount_proper_iff (T : SpanningTree G) (root child : Fin G.n) (marks : Fin G.n→Bool) :
    (0<markedSubtreeCount (rootedOfTree T root) marks child ∧
      markedSubtreeCount (rootedOfTree T root) marks child<markedSubtreeCount (rootedOfTree T root) marks root) ↔
    (∃a,marks a=true ∧(rootedOfTree T root).IsAncestor child a) ∧
      (∃b,marks b=true ∧¬(rootedOfTree T root).IsAncestor child b) :=by
  classical
  let inside:=((rootedOfTree T root).descSet child).filter fun u=>marks u=true
  let outside:=(Finset.univ.filter fun u=>marks u=true).filter fun u=>¬(rootedOfTree T root).IsAncestor child u
  have insideMem : ∀u,u∈inside ↔marks u=true ∧(rootedOfTree T root).IsAncestor child u :=by
    intro u
    simp only [inside,Finset.mem_filter,RootedTree.descSet,Finset.mem_univ,true_and]
    tauto
  have outsideMem : ∀u,u∈outside ↔marks u=true ∧¬(rootedOfTree T root).IsAncestor child u :=by
    intro u
    simp only [outside,Finset.mem_filter,Finset.mem_univ,true_and]
  have partition : (Finset.univ.filter fun u=>marks u=true)=inside∪outside :=by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,insideMem,outsideMem]
    tauto
  have disjoint : Disjoint inside outside :=by
    rw [Finset.disjoint_left]
    intro u hi ho
    exact ((outsideMem u).mp ho).2 ((insideMem u).mp hi).2
  have total : markedSubtreeCount (rootedOfTree T root) marks root=inside.card+outside.card :=by
    rw [markedSubtreeCount_root,partition,Finset.card_union_of_disjoint disjoint]
  change (0< inside.card ∧inside.card<markedSubtreeCount (rootedOfTree T root) marks root) ↔_
  rw [total]
  constructor
  · intro counts
    have positive : 0<outside.card :=by omega
    obtain ⟨a,ha⟩:=Finset.card_pos.mp counts.1
    obtain ⟨b,hb⟩:=Finset.card_pos.mp positive
    exact ⟨⟨a,(insideMem a).mp ha⟩,⟨b,(outsideMem b).mp hb⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have first : 0< inside.card:=Finset.card_pos.mpr ⟨a,(insideMem a).mpr ha⟩
    have second : 0<outside.card:=Finset.card_pos.mpr ⟨b,(outsideMem b).mpr hb⟩
    omega

end SSSP.Local
