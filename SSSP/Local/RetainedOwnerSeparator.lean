import SSSP.Local.OwnerDecompositionConstruction
import SSSP.Outer.RetainedRootedEdgeTree
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

noncomputable def buildRetainedOwnerSeparator (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 Comp (SeparatorState G.n) :=
 Comp.bind (buildStoredRootedTree T G.defaultRoot edges nodup selected) fun rooted=>
 buildSeparatorMarks rooted.val b

theorem buildRetainedOwnerSeparator_val (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 (buildRetainedOwnerSeparator G T b edges nodup selected).val=(buildOwnerSeparator G T b).val := by
 simp only [buildRetainedOwnerSeparator,buildOwnerSeparator,Comp.bind_val',buildRootedTree_val]
 rw [(buildStoredRootedTree T G.defaultRoot edges nodup selected).val.property]

theorem buildRetainedOwnerSeparator_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 (buildRetainedOwnerSeparator G T b edges nodup selected).cost≤106*G.n+4 := by
 have hr := buildStoredRootedTree_cost T G.defaultRoot edges nodup selected
 have hs := buildSeparatorMarks_cost (buildStoredRootedTree T G.defaultRoot edges nodup selected).val.val b
 rw [buildRetainedOwnerSeparator,Comp.bind_cost']
 omega

noncomputable def buildRetainedInitialSeparator (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
    Comp { marks : List (Fin G.n) // marks.toFinset = markSetA0 G T b } := by
  classical
  let marking := buildRetainedOwnerSeparator G T b edges nodup selected
  let raw := collectSeparatorMarks marking.val.marked (List.finRange G.n)
  let chosen := chooseSeparatorFallback G.defaultRoot raw.val
  have hm : marking.val.marked = (rootedOfTree T G.defaultRoot).isPostMark b := by
    funext v
    change (buildRetainedOwnerSeparator G T b edges nodup selected).val.marked v=_
    rw [buildRetainedOwnerSeparator_val]
    exact (buildOwnerSeparator_correct G T b v).2.2
  have hraw : raw.val.toFinset = rawMarks G T b := by
    dsimp only [raw]
    rw [collectSeparatorMarks_val,hm]
    ext v
    simp [rawMarks]
  have hselected : chosen.val.toFinset = markSetA0 G T b := by
    dsimp only [chosen]
    rw [chooseSeparatorFallback_val]
    by_cases hn : raw.val = []
    · have hempty : rawMarks G T b = ∅ := by rw [← hraw,hn]; rfl
      simp [hn,markSetA0,hempty]
    · have hne : (rawMarks G T b).Nonempty := by
        rw [← hraw]
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        have hh : raw.val = [] := by simpa using he
        exact hn hh
      simp [hn,markSetA0,hne,hraw]
  exact { val := ⟨chosen.val,hselected⟩
          trace := marking.trace ++ raw.trace ++ chosen.trace }


theorem buildRetainedInitialSeparator_val (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 (buildRetainedInitialSeparator G T b edges nodup selected).val=(buildInitialSeparator G T b).val := by
 apply Subtype.ext
 change (chooseSeparatorFallback G.defaultRoot (collectSeparatorMarks
  (buildRetainedOwnerSeparator G T b edges nodup selected).val.marked (List.finRange G.n)).val).val=_
 rw [buildRetainedOwnerSeparator_val]
 rfl

theorem buildRetainedInitialSeparator_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 (buildRetainedInitialSeparator G T b edges nodup selected).cost≤109*G.n+7 := by
 have hm := buildRetainedOwnerSeparator_cost G T b edges nodup selected
 have hr := collectSeparatorMarks_cost (buildRetainedOwnerSeparator G T b edges nodup selected).val.marked (List.finRange G.n)
 have hs := chooseSeparatorFallback_cost G.defaultRoot
  (collectSeparatorMarks (buildRetainedOwnerSeparator G T b edges nodup selected).val.marked (List.finRange G.n)).val
 simp only [List.length_finRange] at hr
 unfold buildRetainedInitialSeparator
 simp only [Comp.cost,List.length_append]
 change (buildRetainedOwnerSeparator G T b edges nodup selected).cost+
  (collectSeparatorMarks (buildRetainedOwnerSeparator G T b edges nodup selected).val.marked (List.finRange G.n)).cost+
  (chooseSeparatorFallback G.defaultRoot
   (collectSeparatorMarks (buildRetainedOwnerSeparator G T b edges nodup selected).val.marked (List.finRange G.n)).val).cost≤_
 omega
end SSSP.Local
