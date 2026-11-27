import SSSP.Auxiliary.AuxiliaryComponentConstruction

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
    (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))

theorem graphPieceOf_root_singleton : graphPieceOf D cert (auxRoot D cert) = {auxRoot D cert} := by
  ext v
  constructor
  · intro hv
    apply Finset.mem_singleton.mpr
    by_contra hn
    have hrev : auxRoot D cert ∈ graphPieceOf D cert v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,reachableIn_symm (Finset.mem_filter.mp hv).2⟩
    exact (mem_graphPieceOf_ne_root D cert hn hrev) rfl
  · intro hv
    have he := Finset.mem_singleton.mp hv
    subst v
    exact self_mem_graphPieceOf D cert _

theorem componentPieceCatalog_set : C.components.representatives.toFinset =
    insert (auxRoot D cert) (graphPieceReps D cert) := by
  have hroot : graphPieceRep D cert (auxRoot D cert) = auxRoot D cert := by
    have hh := graphPieceRep_mem D cert (auxRoot D cert)
    rw [graphPieceOf_root_singleton] at hh
    exact Finset.mem_singleton.mp hh
  ext c
  simp only [List.mem_toFinset,C.components.representatives_mem,C.representative_spec,
    Finset.mem_insert]
  constructor
  · intro hc
    by_cases hn : c = auxRoot D cert
    · exact Or.inl hn
    · exact Or.inr (Finset.mem_image.mpr ⟨c,(mem_nonRootVerts_iff D cert c).mpr hn,hc⟩)
  · rintro (rfl | hc)
    · exact hroot
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
      exact graphPieceRep_idemp D cert v

theorem componentPieceCatalog_card_sum :
    (C.components.representatives.map fun c => (graphPieceOf D cert c).card).sum = (auxGraph D cert).n := by
  have hconvert : ∀ (xs : List (Fin (auxGraph D cert).n)), xs.Nodup →
      (xs.map fun c => (graphPieceOf D cert c).card).sum =
        ∑ c ∈ xs.toFinset, (graphPieceOf D cert c).card := by
    intro xs
    induction xs with
    | nil => simp
    | cons c cs ih =>
      intro hnd
      obtain ⟨hc,hcs⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons,List.sum_cons,List.toFinset_cons,
        Finset.sum_insert (List.mem_toFinset.not.mpr hc),ih hcs]
  rw [hconvert _ C.components.representatives_nodup,componentPieceCatalog_set C]
  have hn : auxRoot D cert ∉ graphPieceReps D cert := by
    intro hh
    exact ((mem_nonRootVerts_iff D cert _).mp (graphPieceReps_subset_nonRoot D cert hh)) rfl
  rw [Finset.sum_insert hn,graphPieceOf_root_singleton,Finset.card_singleton,sum_graphPiece_card]
  have h := Finset.card_erase_add_one (Finset.mem_univ (auxRoot D cert))
  simpa only [nonRootVerts,Finset.card_univ,Fintype.card_fin,Nat.add_comm] using h

end SSSP.Auxiliary
