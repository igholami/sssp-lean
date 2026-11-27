import SSSP.Local.PivotCorridorGraph

set_option autoImplicit false
namespace SSSP.Local.OwnerDecomp
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem readPivotCorridor_of_ancestor {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (a v : Fin G.n)
    (hc : IsCorridor G T (pivotSetA G T b) a v)
    (hav : (rootedOfTree T data.root).IsAncestor a v) :
    ∃ edge, (readPivotCorridor data v).val = some edge ∧
      edge.src = v ∧ edge.dst = a ∧ edge.weight = b_T T a v := by
  have hn : treeParent T data.root v ≠ none := by
    intro hp
    have hd := (rootedOfTree T data.root).depth_root v hp
    have hda : (rootedOfTree T data.root).depth a = (rootedOfTree T data.root).depth v := by
      have hh := hav.1
      omega
    exact hc.2.2.1 ((rootedOfTree T data.root).isAncestor_of_eq_depth hav
      ((rootedOfTree T data.root).isAncestor_refl v) hda)
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hn
  have hmarked : data.pivot = fun z => decide (z ∈ pivotSetA G T b) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using data.pivot_spec z
  have hroot : ∀ z, treeParent T data.root z = none → data.pivot z = true := by
    intro z hz
    have he := (treeParent_eq_none_iff T data.root z).mp hz
    apply (data.pivot_spec z).mpr
    simpa only [he] using data.root_pivot
  have ha := nearestProperAncestor_eq_of_corridor G T b data.root a v p data.root_pivot hc hav hp
  have hnear : data.nearest p = a := by
    rw [data.nearest_spec,data.rooted.forest_eq,hmarked,ha]
  let cut := corridorCutEdge G T v a hc.2.2.1.symm
  let edge : PivotCorridorEdge G := ⟨v,a,cut,G.w cut⟩
  refine ⟨edge,?_,rfl,rfl,?_⟩
  · rw [readPivotCorridor_val,data.rooted.forest_eq]
    change (match treeParent T data.root v with
      | none => none
      | some p => ((extendCorridorMaximum G.toMultigraph
          (data.rooted.edge v) (data.maximum p)).val).map
          (fun e => ⟨v,data.nearest p,e,G.w e⟩)) = some edge
    rw [hp]
    dsimp only
    rw [data.maximum_spec,data.rooted.edge_eq,
      corridorIncomingMaximum G T data.root data.pivot hroot v p hp,hmarked,ha,
      scanCorridorMaximum_canonical G T v a hc.2.2.1.symm,hnear]
    rfl
  · exact (corridorCutEdge_spec G T v a hc.2.2.1.symm).2.2.1.trans (b_T_comm T v a)

/-- The actual scanned list contains every pivot corridor, in one of its two
orientations, with exactly its physical bottleneck weight. -/
theorem collectPivotCorridors_complete {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (vs : List (Fin G.n))
    (hvs : ∀ v, v ∈ vs ↔ v ∈ pivotSetA G T b) (p q : Fin G.n)
    (hc : IsCorridor G T (pivotSetA G T b) p q) :
    ∃ edge ∈ (collectPivotCorridors data vs).val,
      ((edge.src = p ∧ edge.dst = q) ∨ (edge.src = q ∧ edge.dst = p)) ∧
        edge.weight = b_T T p q := by
  rcases corridor_ancestor_comparable G T b data.root p q data.root_pivot hc with hpq | hqp
  · obtain ⟨edge,hr,hs,hd,hw⟩ := readPivotCorridor_of_ancestor data p q hc hpq
    refine ⟨edge,?_,Or.inr ⟨hs,hd⟩,hw⟩
    exact (collectPivotCorridors_mem data vs edge).mpr ⟨q,(hvs q).mpr hc.2.1,hr⟩
  · obtain ⟨edge,hr,hs,hd,hw⟩ := readPivotCorridor_of_ancestor data q p (isCorridor_symm G T hc) hqp
    refine ⟨edge,?_,Or.inl ⟨hs,hd⟩,hw.trans (b_T_comm T q p)⟩
    exact (collectPivotCorridors_mem data vs edge).mpr ⟨p,(hvs p).mpr hc.1,hr⟩

end SSSP.Local.OwnerDecomp
