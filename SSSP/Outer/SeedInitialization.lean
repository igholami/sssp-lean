import SSSP.Outer.ShortestPaths

namespace SSSP.Outer
open SSSP.Model SSSP.Evaluation SSSP.Local

/-- The concrete singleton offer list agrees with the seeded hierarchy's offer map. -/
theorem outer_reducedInit_eq {G : PosGraph} (s : Fin G.n)
    (R : OuterHierarchyResult G) :
    (reduceInitOffers R.D_out [(R.nativeEntry s, 0)]).val =
      (mkOuterSeeded s R).initOffer := by
  funext x
  obtain ⟨hupper, hlower, _⟩ := reduceInitOffers_spec R.D_out [(R.nativeEntry s, 0)]
  change _ = if x = R.nativeEntry s then (0 : WithTop ℝ) else ⊤
  split_ifs with hx
  · subst x
    apply le_antisymm
    · exact hupper _ 0 (by simp)
    · apply hlower
      intro v hv
      simpa using (show v = 0 from congrArg Prod.snd (List.mem_singleton.mp hv)).ge
  · apply top_unique
    apply hlower
    intro v hv
    exact False.elim (hx (congrArg Prod.fst (List.mem_singleton.mp hv)))

theorem outer_reducedInitStored_eq {G : PosGraph} (s : Fin G.n)
 (R : OuterHierarchyResult G) :
 (reduceInitOffers R.D_out [(R.nativeEntry s,0)]).val=(mkOuterSeededStored s R).initOffer :=
 outer_reducedInit_eq s R

end SSSP.Outer
