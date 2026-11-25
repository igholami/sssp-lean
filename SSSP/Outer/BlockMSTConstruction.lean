import SSSP.Local.ThresholdComponents
import SSSP.Primitives.PreparedMST

/-! Traced block MST construction. Unlike a budget emission, this computation
returns the value produced by the MST primitive itself. -/
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open SSSP.Local.RadialParams

theorem blockMultigraph_canonicalAdj {G : PosGraph} (P : RadialParams G) (B : Fin P.numBlocks) :
    ∀ z, (blockMultigraph P B).adj z = (List.finRange (blockMultigraph P B).m).filter
      (fun e => decide ((blockMultigraph P B).u e = z ∨ (blockMultigraph P B).v e = z)) := by
  intro z
  rfl

theorem blockMultigraph_n_pos {G : PosGraph} (P : RadialParams G) (B : Fin P.numBlocks) :
    1 ≤ (blockMultigraph P B).n := blockSize_pos P B

noncomputable def buildBlockMST {G : PosGraph} (P : RadialParams G)
    (B : Fin P.numBlocks) : Comp (SpanningTree (blockMultigraph P B)) :=
  buildMSTWithAdjacency (blockMultigraph P B) (blockMultigraph_canonicalAdj P B)
    (blockMultigraph_connected P B) (blockMultigraph_n_pos P B)

@[simp] theorem buildBlockMST_val {G : PosGraph} (P : RadialParams G)
    (B : Fin P.numBlocks) : (buildBlockMST P B).val = blockMST P B := by
  simp only [buildBlockMST, buildMSTWithAdjacency_val]
  rfl

theorem buildBlockMST_correct {G : PosGraph} (P : RadialParams G)
    (B : Fin P.numBlocks) : (buildBlockMST P B).val.IsMST := by
  rw [buildBlockMST_val]
  exact blockMST_isMST P B

theorem buildBlockMST_cost {G : PosGraph} (P : RadialParams G)
    (B : Fin P.numBlocks) :
    ((buildBlockMST P B).cost : ℝ) ≤
      2010 * (((blockMultigraph P B).m : ℝ) +
        ((blockMultigraph P B).n : ℝ) * tau (blockMultigraph P B).n) := by
  unfold buildBlockMST
  rw [buildMSTWithAdjacency_cost, Nat.cast_add]
  have hmst := buildMST_cost (blockMultigraph P B)
    (blockMultigraph_connected P B) (blockMultigraph_n_pos P B)
  have hadj := buildIncidences_cost (blockMultigraph P B).u (blockMultigraph P B).v
    (List.finRange (blockMultigraph P B).m)
  rw [List.length_finRange] at hadj
  have hadjR : ((buildIncidences (blockMultigraph P B).u (blockMultigraph P B).v
      (List.finRange (blockMultigraph P B).m)).cost : ℝ) ≤
      ((blockMultigraph P B).n : ℝ) + 7 * ((blockMultigraph P B).m : ℝ) := by
    exact_mod_cast hadj
  have ht := tau_ge_two (blockMultigraph P B).n
  have hn : (0 : ℝ) ≤ (blockMultigraph P B).n := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (blockMultigraph P B).m := Nat.cast_nonneg _
  nlinarith

/-- Execute the MST primitive for each block in the supplied list. -/
noncomputable def buildBlockMSTList {G : PosGraph} (P : RadialParams G) :
    List (Fin P.numBlocks) → Comp (List (Sigma fun B => SpanningTree (blockMultigraph P B)))
  | [] => Comp.pure []
  | B :: rest => Comp.bind (buildBlockMST P B) fun tree =>
      Comp.bind (buildBlockMSTList P rest) fun trees =>
        Comp.pure (⟨B, tree⟩ :: trees)

@[simp] theorem buildBlockMSTList_val {G : PosGraph} (P : RadialParams G)
    (blocks : List (Fin P.numBlocks)) :
    (buildBlockMSTList P blocks).val = blocks.map (fun B => ⟨B, blockMST P B⟩) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih => simp only [buildBlockMSTList, Comp.bind_val', Comp.pure_val,
      buildBlockMST_val, ih, List.map_cons]

@[simp] theorem buildBlockMSTList_cost {G : PosGraph} (P : RadialParams G)
    (blocks : List (Fin P.numBlocks)) :
    (buildBlockMSTList P blocks).cost =
      (blocks.map (fun B => (buildBlockMST P B).cost)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih => simp only [buildBlockMSTList, Comp.bind_cost', Comp.pure_cost,
      add_zero, ih, List.map_cons, List.sum_cons]

theorem sum_blockSize_eq {G : PosGraph} (P : RadialParams G) :
    (∑ B : Fin P.numBlocks, blockSize P B) = Fintype.card (StateVertex P) := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (StateVertex P)) (Finset.univ : Finset (Fin P.numBlocks)) P.blockOf
  simpa only [blockSize, blockStates, Finset.mem_univ, Finset.filter_true,
    Finset.card_univ] using h

theorem sum_bucketIntrastateEdges_length {G : PosGraph} (P : RadialParams G)
    (ts : List (StateVertex P × StateVertex P × Fin G.m)) :
    (∑ B : Fin P.numBlocks, (bucketIntrastateEdges P ts B).length) = ts.length := by
  classical
  induction ts with
  | nil => simp [bucketIntrastateEdges]
  | cons t ts ih =>
    have hf : (fun B => (bucketIntrastateEdges P (t :: ts) B).length) =
        (fun B => (bucketIntrastateEdges P ts B).length + if B = P.blockOf t.1 then 1 else 0) := by
      funext B
      by_cases hb : B = P.blockOf t.1
      · subst B; simp [bucketIntrastateEdges]
      · simp [bucketIntrastateEdges, Function.update_of_ne hb, hb]
    rw [hf, Finset.sum_add_distrib, ih]
    simp

theorem sum_blockMultigraph_edges_le {G : PosGraph} (P : RadialParams G) :
    (∑ B : Fin P.numBlocks, (blockMultigraph P B).m) ≤ 64 * G.m := by
  classical
  calc
    (∑ B : Fin P.numBlocks, (blockMultigraph P B).m) ≤
        ∑ B : Fin P.numBlocks, (bucketIntrastateEdges P (scanIntrastateEdges P) B).length := by
      apply Finset.sum_le_sum
      intro B _
      exact List.length_filterMap_le _ _
    _ = (scanIntrastateEdges P).length := sum_bucketIntrastateEdges_length P _
    _ ≤ 64 * G.m := scanIntrastateEdges_length_le P

noncomputable def blockTreeTable {G : PosGraph} (P : RadialParams G) :
    List (Sigma fun B => SpanningTree (blockMultigraph P B)) →
      (∀ B, Option (SpanningTree (blockMultigraph P B)))
  | [] => fun _ => none
  | t :: ts => Function.update (blockTreeTable P ts) t.1 (some t.2)

noncomputable def buildBlockTreeTable {G : PosGraph} (P : RadialParams G) :
    List (Sigma fun B => SpanningTree (blockMultigraph P B)) →
      Comp (∀ B, Option (SpanningTree (blockMultigraph P B)))
  | [] => Comp.pure (fun _ => none)
  | t :: ts => Comp.bind (buildBlockTreeTable P ts) fun table =>
      Comp.emit .arrayWrite (Function.update table t.1 (some t.2))

@[simp] theorem buildBlockTreeTable_val {G : PosGraph} (P : RadialParams G)
    (trees : List (Sigma fun B => SpanningTree (blockMultigraph P B))) :
    (buildBlockTreeTable P trees).val = blockTreeTable P trees := by
  induction trees with
  | nil => rfl
  | cons t ts ih => simp only [buildBlockTreeTable, Comp.bind_val', Comp.emit_val,
      blockTreeTable, ih]

@[simp] theorem buildBlockTreeTable_cost {G : PosGraph} (P : RadialParams G)
    (trees : List (Sigma fun B => SpanningTree (blockMultigraph P B))) :
    (buildBlockTreeTable P trees).cost = trees.length := by
  induction trees with
  | nil => rfl
  | cons t ts ih => simp only [buildBlockTreeTable, Comp.bind_cost', Comp.emit_cost,
      List.length_cons, ih]

theorem blockTreeTable_map {G : PosGraph} (P : RadialParams G)
    (blocks : List (Fin P.numBlocks)) (B : Fin P.numBlocks) (hB : B ∈ blocks) :
    blockTreeTable P (blocks.map fun C => ⟨C,blockMST P C⟩) B = some (blockMST P B) := by
  classical
  induction blocks with
  | nil => simp at hB
  | cons C cs ih =>
    by_cases h : B = C
    · subst B; simp [blockTreeTable]
    · simp only [List.mem_cons] at hB
      have hm : B ∈ cs := hB.resolve_left h
      simp only [List.map_cons, blockTreeTable, Function.update_of_ne h]
      exact ih hm

/-- Run all block MST primitives and store their actual returned trees in an array.
The empty table contains no semantic tree defaults. -/
noncomputable def buildAllBlockMSTs {G : PosGraph} (P : RadialParams G) :
    Comp (∀ B, SpanningTree (blockMultigraph P B)) := by
  classical
  let trees := buildBlockMSTList P (List.finRange P.numBlocks)
  let table := buildBlockTreeTable P trees.val
  have htable : ∀ B, table.val B = some (blockMST P B) := by
    intro B
    dsimp only [table]
    rw [buildBlockTreeTable_val]
    dsimp only [trees]
    rw [buildBlockMSTList_val]
    exact blockTreeTable_map P _ B (List.mem_finRange B)
  exact { val := fun B => (table.val B).get (by rw [htable]; trivial)
          trace := trees.trace ++ table.trace }

@[simp] theorem buildAllBlockMSTs_val {G : PosGraph} (P : RadialParams G) :
    (buildAllBlockMSTs P).val = blockMST P := by
  classical
  funext B
  unfold buildAllBlockMSTs
  dsimp only
  have h := blockTreeTable_map P (List.finRange P.numBlocks) B (List.mem_finRange B)
  simp only [buildBlockTreeTable_val, buildBlockMSTList_val] at *
  simp only [h, Option.get_some]

theorem buildAllBlockMSTs_cost_eq {G : PosGraph} (P : RadialParams G) :
    (buildAllBlockMSTs P).cost =
      (∑ B : Fin P.numBlocks, (buildBlockMST P B).cost) + P.numBlocks := by
  classical
  unfold buildAllBlockMSTs Comp.cost
  simp only [List.length_append]
  change (buildBlockMSTList P (List.finRange P.numBlocks)).cost +
    (buildBlockTreeTable P (buildBlockMSTList P (List.finRange P.numBlocks)).val).cost = _
  rw [buildBlockTreeTable_cost, buildBlockMSTList_val, List.length_map, List.length_finRange,
    buildBlockMSTList_cost, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

theorem buildAllBlockMSTs_cost_le {G : PosGraph} (P : RadialParams G) :
    ((buildAllBlockMSTs P).cost : ℝ) ≤
      200000 * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  classical
  have hsumN := sum_blockSize_eq P
  have hcard := P.card_stateVertex_le
  have hsumM := sum_blockMultigraph_edges_le P
  have hsize : ∀ B, blockSize P B ≤ 4 * G.n := by
    intro B
    have hh : blockSize P B ≤ ∑ C : Fin P.numBlocks, blockSize P C :=
      Finset.single_le_sum (fun C _ => Nat.zero_le _) (Finset.mem_univ B)
    omega
  have hblocks : P.numBlocks ≤ 4 * G.n := by
    have hh : (∑ _B : Fin P.numBlocks, 1) ≤ ∑ B : Fin P.numBlocks, blockSize P B :=
      Finset.sum_le_sum (fun B _ => blockSize_pos P B)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hh
    omega
  have ht : ∀ B, tau (blockMultigraph P B).n ≤ 2 * tau G.n := by
    intro B
    exact (tau_mono (hsize B)).trans (tau_four_mul_le G.n)
  have hmR : (∑ B : Fin P.numBlocks, ((blockMultigraph P B).m : ℝ)) ≤ 64 * (G.m : ℝ) := by
    exact_mod_cast hsumM
  have hnR : (∑ B : Fin P.numBlocks, (blockSize P B : ℝ)) ≤ 4 * (G.n : ℝ) := by
    exact_mod_cast hsumN.le.trans hcard
  have hbR : (P.numBlocks : ℝ) ≤ 4 * (G.n : ℝ) := by exact_mod_cast hblocks
  have hwork : (∑ B : Fin P.numBlocks, ((buildBlockMST P B).cost : ℝ)) ≤
      2010 * (64 * (G.m : ℝ) + 8 * (G.n : ℝ) * tau G.n) := by
    calc
      _ ≤ ∑ B : Fin P.numBlocks, 2010 * (((blockMultigraph P B).m : ℝ) +
          (blockSize P B : ℝ) * (2 * tau G.n)) := by
        apply Finset.sum_le_sum
        intro B _
        have hc := buildBlockMST_cost P B
        change ((buildBlockMST P B).cost : ℝ) ≤ 2010 *
          (((blockMultigraph P B).m : ℝ) + (blockSize P B : ℝ) * tau (blockMultigraph P B).n) at hc
        have hmul := mul_le_mul_of_nonneg_left (ht B) (Nat.cast_nonneg (blockSize P B) : (0 : ℝ) ≤ _)
        exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right hmul _) (by norm_num))
      _ = 2010 * ((∑ B : Fin P.numBlocks, ((blockMultigraph P B).m : ℝ)) +
          (∑ B : Fin P.numBlocks, (blockSize P B : ℝ)) * (2 * tau G.n)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_right hnR (show 0 ≤ 2 * tau G.n by linarith [tau_ge_two G.n])
        nlinarith
  rw [buildAllBlockMSTs_cost_eq, Nat.cast_add, Nat.cast_sum]
  have ht2 := tau_ge_two G.n
  have hn0 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  nlinarith

noncomputable def buildCertifiedBlockMSTs {G : PosGraph} (P : RadialParams G) :
    Comp { trees : ∀ B, SpanningTree (blockMultigraph P B) // ∀ B, (trees B).IsMST } :=
  { val := ⟨(buildAllBlockMSTs P).val, by
      intro B
      rw [buildAllBlockMSTs_val]
      exact blockMST_isMST P B⟩
    trace := (buildAllBlockMSTs P).trace }

@[simp] theorem buildCertifiedBlockMSTs_cost {G : PosGraph} (P : RadialParams G) :
    (buildCertifiedBlockMSTs P).cost = (buildAllBlockMSTs P).cost := rfl

noncomputable def buildCertifiedBlockBuckets {G : PosGraph} (P : RadialParams G) :
    Comp { buckets : Fin P.numBlocks → List (StateVertex P × StateVertex P × Fin G.m) //
      buckets = bucketIntrastateEdges P (scanIntrastateEdges P) } :=
  { val := ⟨(buildIntrastateBuckets P (scanIntrastateEdges P)).val,
      buildIntrastateBuckets_val P _⟩
    trace := (buildIntrastateBuckets P (scanIntrastateEdges P)).trace }

@[simp] theorem buildCertifiedBlockBuckets_cost {G : PosGraph} (P : RadialParams G) :
    (buildCertifiedBlockBuckets P).cost = (buildIntrastateBuckets P (scanIntrastateEdges P)).cost := rfl

end SSSP.Outer
