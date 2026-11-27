import SSSP.Local.OwnerDeletedComponentConnectivity

/-! The paper's linear corridor charging: a path inside one deleted component
uses only vertices in its unique label fiber, and all fibers partition n. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem sum_component_fiber_cards {n : ℕ} (labels : Fin n→Fin n) :
    (∑row : Fin n,(Finset.univ.filter fun v=>labels v=row).card)=n :=by
  calc
    (∑row : Fin n,(Finset.univ.filter fun v=>labels v=row).card)=
        ∑row : Fin n,∑v : Fin n,if labels v=row then 1 else 0 :=by
      simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    _=∑v : Fin n,∑row : Fin n,if labels v=row then 1 else 0:=Finset.sum_comm
    _=n:=by simp

 theorem deletedComponent_path_fiber_bound {G : Multigraph} (T : SpanningTree G) (root : Fin G.n)
    (pivot : Fin G.n→Bool) (labels : Fin G.n→Fin G.n)
    (anchors : ∀v,labels v=deletedComponentAnchor (rootedOfTree T root) pivot v)
    (row x y : Fin G.n) (lx : labels x=row) (ly : labels y=row)
    (nx : pivot x=false) (ny : pivot y=false) :
    (treePath T x y).edges<(Finset.univ.filter fun v=>labels v=row).card :=by
  have same : deletedComponentAnchor (rootedOfTree T root) pivot x=
      deletedComponentAnchor (rootedOfTree T root) pivot y:=
    (anchors x).symm.trans ((lx.trans ly.symm).trans (anchors y))
  have avoid:=(deletedComponentAnchor_eq_iff_path T root pivot x y nx ny).mp same
  have allLabels : ∀z∈(treePath T x y).support,labels z=row :=by
    intro z member
    have hprefix : ∀w∈(treePath T x z).support,pivot w=false :=by
      intro w contains
      apply avoid w
      have split:=treePath_split T member
      rw [←split,walk_support_append_mem]
      exact Or.inl contains
    have equal:=deletedComponentAnchor_eq_of_path T root pivot x z hprefix
    exact (anchors z).trans (equal.symm.trans ((anchors x).symm.trans lx))
  have subset : (treePath T x y).support.toFinset⊆Finset.univ.filter (fun v=>labels v=row) :=by
    intro z member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,allLabels z (List.mem_toFinset.mp member)⟩
  have cardinal:=Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup (treePath_nodup T x y),(treePath T x y).support_length] at cardinal
  omega

end SSSP.Local
