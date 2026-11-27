import SSSP.Outer.StoredMacroNameMinimumSpec
import SSSP.Outer.OuterScales
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

 theorem storedMacroName_pointer (data : AuxEdgeTables D cert)
    (e : Fin (outerPrunedGraph D cert hmst).m)
    (hm : (outerRadialParams D cert hmst).isMacro e=true) :
    data.names (outerPrunedOrigEdge D cert e)=some (outerMacroDictIdx D cert hmst e hm) :=
  data.names_correct _ (outerPruned_macro_interowner D cert hmst e hm)

 theorem storedMacroName_membership (data : AuxEdgeTables D cert) (idx : Fin cert.dict.length) (w : ℝ) :
    (∃r∈(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data),
      StoredNameMatches r idx ∧ r.weight=w) ↔
      ∃e∈macroEdgesWithIdx D cert hmst idx,(outerPrunedGraph D cert hmst).w e=w := by
  constructor
  · rintro ⟨r,hr,hm,hw⟩
    obtain ⟨original,ho,rfl⟩:=List.mem_map.mp hr
    let e:=outerPrunedEdgeIdx D cert original ho
    have hm' : (outerRadialParams D cert hmst).isMacro e=true := by
      change isOuterMacro D cert (outerPrunedOrigEdge D cert e)=true
      rw [outerPrunedOrigEdge_idx]
      exact hm.1
    have hn : data.names (outerPrunedOrigEdge D cert e)=some idx := by
      rw [outerPrunedOrigEdge_idx]
      exact hm.2
    have hi : outerMacroDictIdx D cert hmst e hm'=idx :=
      Option.some.inj ((storedMacroName_pointer D cert hmst data e hm').symm.trans hn)
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm',hi⟩,?_⟩
    change G.w (outerPrunedOrigEdge D cert e)=w
    rw [outerPrunedOrigEdge_idx]
    exact hw
  · rintro ⟨e,he,hw⟩
    obtain ⟨hm,hi⟩:=(Finset.mem_filter.mp he).2
    refine ⟨storedOuterEdgeSpec D cert data (outerPrunedOrigEdge D cert e),
      List.mem_map.mpr ⟨_,List.getElem_mem e.isLt,rfl⟩,?_,hw⟩
    exact ⟨hm,(storedMacroName_pointer D cert hmst data e hm).trans (congrArg some hi)⟩

/-- The computed optional registers contain exactly the paper's compressed
physical names on used dictionary entries. Unused entries stay absent. -/
theorem storedMacroNameMinimum_eq (data : AuxEdgeTables D cert)
    (records : List (StoredOuterEdge G.n G.m cert.dict.length))
    (hr : records=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data))
    (idx : Fin cert.dict.length) :
    storedNameMinimum records idx=
      if (macroEdgesWithIdx D cert hmst idx).Nonempty then some (compressedName D cert hmst idx) else none := by
  have hs:=storedNameMinimum_spec records idx
  have hmembership : ∀w,(∃r∈records,StoredNameMatches r idx ∧ r.weight=w) ↔
      ∃e∈macroEdgesWithIdx D cert hmst idx,(outerPrunedGraph D cert hmst).w e=w := by
    intro w
    rw [hr]
    exact storedMacroName_membership D cert hmst data idx w
  cases hc:storedNameMinimum records idx with
  | none=>
    simp only [hc,StoredNameMinimumSpec] at hs
    rw [if_neg]
    rintro ⟨e,he⟩
    obtain ⟨r,hr,hm,_⟩:=(hmembership _).mpr ⟨e,he,rfl⟩
    exact hs r hr hm
  | some w=>
    simp only [hc,StoredNameMinimumSpec] at hs
    obtain ⟨e,he,hw⟩:=(hmembership w).mp hs.1
    have hne : (macroEdgesWithIdx D cert hmst idx).Nonempty:=⟨e,he⟩
    rw [if_pos hne]
    apply congrArg some
    unfold compressedName
    rw [dif_pos hne]
    apply le_antisymm
    · have hmem:=Finset.min'_mem ((macroEdgesWithIdx D cert hmst idx).image (outerPrunedGraph D cert hmst).w) (hne.image _)
      obtain ⟨e',he',heq⟩:=Finset.mem_image.mp hmem
      obtain ⟨r,hr,hm,hrw⟩:=(hmembership _).mpr ⟨e',he',heq⟩
      exact (hs.2 r hr hm).trans_eq hrw
    · rw [←hw]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
end SSSP.Outer
