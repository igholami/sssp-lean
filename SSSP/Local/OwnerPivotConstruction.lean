import SSSP.Local.OwnerDecompositionConstruction

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

private theorem selectedEdge_unique {G : Multigraph} (T : SpanningTree G)
    (x y : Fin G.n) (hxy : x ≠ y) (e f : Fin G.m)
    (he : e ∈ T.edges) (hf : f ∈ T.edges) (hse : G.EdgeStep x y e)
    (hsf : G.EdgeStep x y f) : e = f := by
  have hne : (Multigraph.Walk.cons e hse (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support,List.nodup_cons,List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have hnf : (Multigraph.Walk.cons f hsf (.nil y)).support.Nodup := by
    simp only [Multigraph.Walk.support,List.nodup_cons,List.mem_singleton]
    exact ⟨hxy,by simp⟩
  have h1 := treePath_unique T (.cons e hse (.nil y)) hne ⟨he,trivial⟩
  have h2 := treePath_unique T (.cons f hsf (.nil y)) hnf ⟨hf,trivial⟩
  simpa only [Multigraph.Walk.edgeList,List.cons.injEq,and_true] using
    congrArg (Multigraph.Walk.edgeList G) (h1.trans h2.symm)

theorem buildTreeSearchNetwork_adj_nodup {G : Multigraph} (T : SpanningTree G)
    (v : Fin G.n) : ((buildTreeSearchNetwork T).val.adj v).Nodup := by
  change ((buildNeighborArrays G (buildIncidences G.u G.v T.edges.toList).val
    (List.finRange G.n)).val v).Nodup
  rw [buildNeighborArrays_val]
  simp only [List.mem_finRange,↓reduceIte,buildIncidences_val]
  apply List.Nodup.map_on _ (T.edges.nodup_toList.filter _)
  intro e he f hf hef
  obtain ⟨he,hi⟩ := List.mem_filter.mp he
  obtain ⟨hf,hj⟩ := List.mem_filter.mp hf
  have heT := Finset.mem_toList.mp he
  have hfT := Finset.mem_toList.mp hf
  have hse := G.edgeStep_otherEnd (of_decide_eq_true hi)
  have hsf := G.edgeStep_otherEnd (of_decide_eq_true hj)
  rw [← hef] at hsf
  have hn : v ≠ G.otherEnd v e := by
    intro h
    rw [← h] at hse
    apply T.no_loop heT
    rcases hse with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact h1.trans h2.symm
  exact selectedEdge_unique T v _ hn e f heT hfT hse hsf

noncomputable def countActiveNeighbors {n : ℕ} (active : Fin n → Bool) :
    List (Fin n) → Comp ℕ
  | [] => Comp.pure 0
  | v :: vs => Comp.bind (countActiveNeighbors active vs) fun total =>
      Comp.bind (Comp.emit .arrayRead (active v)) fun bit =>
        Comp.bind (Comp.emit .branch bit) fun take =>
          if take then Comp.emit .wordAdd (total + 1) else Comp.pure total

@[simp] theorem countActiveNeighbors_val {n : ℕ} (active : Fin n → Bool)
    (vs : List (Fin n)) :
    (countActiveNeighbors active vs).val = (vs.filter active).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [countActiveNeighbors,Comp.bind_val',Comp.emit_val,ih]
    cases h : active v <;> simp [h]

theorem countActiveNeighbors_cost {n : ℕ} (active : Fin n → Bool)
    (vs : List (Fin n)) : (countActiveNeighbors active vs).cost ≤ 3 * vs.length := by
  induction vs with
  | nil => simp [countActiveNeighbors]
  | cons v vs ih =>
    simp only [countActiveNeighbors,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases h : active v <;> simp only [h,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,
      Comp.emit_cost,List.length_cons] <;> omega

theorem countActiveNeighbors_steiner (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (active : Fin G.n → Bool)
    (ha : ∀ v, active v = true ↔ v ∈ steinerSet G T b) (v : Fin G.n) :
    (countActiveNeighbors active ((buildTreeSearchNetwork T).val.adj v)).val =
      (steinerNeighbors G T b v).card := by
  rw [countActiveNeighbors_val]
  have hn := (buildTreeSearchNetwork_adj_nodup T v).filter active
  have hs : (((buildTreeSearchNetwork T).val.adj v).filter active).toFinset =
      steinerNeighbors G T b v := by
    ext u
    simp only [List.mem_toFinset,List.mem_filter,
      (buildTreeSearchNetwork T).val.adj_mem,ha,steinerNeighbors,
      Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  rw [← hs,List.toFinset_card_of_nodup hn]

noncomputable def pivotFlagStep {n : ℕ} (adj : Fin n → List (Fin n))
    (marks active output : Fin n → Bool) (v : Fin n) : Comp (Fin n → Bool) :=
  Comp.bind (Comp.emit .arrayRead (adj v)) fun neighbors =>
    Comp.bind (countActiveNeighbors active neighbors) fun degree =>
      Comp.bind (Comp.emit .arrayRead (active v)) fun inside =>
        Comp.bind (Comp.emit .arrayRead (marks v)) fun marked =>
          Comp.bind (Comp.emit .wordCmp (decide (3 ≤ degree))) fun branching =>
            Comp.bind (Comp.emit .wordCmp (inside && branching)) fun added =>
              Comp.bind (Comp.emit .wordCmp (marked || added)) fun chosen =>
                Comp.emit .arrayWrite (Function.update output v chosen)

@[simp] theorem pivotFlagStep_at {n : ℕ} (adj : Fin n → List (Fin n))
    (marks active output : Fin n → Bool) (v : Fin n) :
    (pivotFlagStep adj marks active output v).val v = true ↔
      marks v = true ∨ active v = true ∧ 3 ≤ ((adj v).filter active).length := by
  simp [pivotFlagStep,Comp.bind_val',Comp.emit_val]

theorem pivotFlagStep_cost {n : ℕ} (adj : Fin n → List (Fin n))
    (marks active output : Fin n → Bool) (v : Fin n) :
    (pivotFlagStep adj marks active output v).cost ≤ 7 + 3 * (adj v).length := by
  have h := countActiveNeighbors_cost active (adj v)
  simp only [pivotFlagStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  omega

noncomputable def pivotFlagLoop {n : ℕ} (adj : Fin n → List (Fin n))
    (marks active : Fin n → Bool) : List (Fin n) → Comp (Fin n → Bool)
  | [] => Comp.emitN .arrayWrite n (fun _ => false)
  | v :: vs => Comp.bind (pivotFlagLoop adj marks active vs) fun output =>
      pivotFlagStep adj marks active output v

theorem pivotFlagLoop_val {n : ℕ} (adj : Fin n → List (Fin n))
    (marks active : Fin n → Bool) (vs : List (Fin n)) (z : Fin n) :
    (pivotFlagLoop adj marks active vs).val z = true ↔ z ∈ vs ∧
      (marks z = true ∨ active z = true ∧ 3 ≤ ((adj z).filter active).length) := by
  induction vs with
  | nil => simp [pivotFlagLoop]
  | cons v vs ih =>
    simp only [pivotFlagLoop,Comp.bind_val']
    by_cases hz : z = v
    · subst z
      rw [pivotFlagStep_at]
      simp
    · simp only [pivotFlagStep,Comp.bind_val',Comp.emit_val,
        Function.update_of_ne hz,ih,List.mem_cons,hz,false_or]

theorem pivotFlagLoop_cost {n : ℕ} (adj : Fin n → List (Fin n))
    (marks active : Fin n → Bool) (vs : List (Fin n)) :
    (pivotFlagLoop adj marks active vs).cost ≤ n + 7 * vs.length +
      3 * (vs.map fun v => (adj v).length).sum := by
  induction vs with
  | nil => simp [pivotFlagLoop]
  | cons v vs ih =>
    have hs := pivotFlagStep_cost adj marks active (pivotFlagLoop adj marks active vs).val v
    simp only [pivotFlagLoop,Comp.bind_cost',List.length_cons,List.map_cons,List.sum_cons]
    omega

noncomputable def buildOwnerPivotFlags (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) :
    Comp {flags : Fin G.n → Bool // ∀ v, flags v = true ↔ v ∈ pivotSetA G T b} := by
  let selected := buildInitialSeparator G T b
  let marked := buildMembershipFlags selected.val.1
  let steiner := buildSteinerFlags G T b
  let network := buildTreeSearchNetwork T
  let output := pivotFlagLoop network.val.adj marked.val steiner.val.1 (List.finRange G.n)
  have hm : ∀ v, marked.val v = true ↔ v ∈ markSetA0 G T b := by
    intro v
    rw [buildMembershipFlags_val]
    simp only [decide_eq_true_eq]
    exact List.mem_toFinset.symm.trans (Iff.of_eq
      (congrArg (fun S : Finset (Fin G.n) => v ∈ S) selected.val.2))
  have ho : ∀ v, output.val v = true ↔ v ∈ pivotSetA G T b := by
    intro v
    rw [pivotFlagLoop_val]
    simp only [List.mem_finRange,true_and,hm,steiner.val.2]
    have hc := countActiveNeighbors_steiner G T b steiner.val.1 steiner.val.2 v
    rw [countActiveNeighbors_val] at hc
    rw [hc]
    simp only [pivotSetA,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  exact { val := ⟨output.val,ho⟩
          trace := selected.trace ++ marked.trace ++ steiner.trace ++ network.trace ++ output.trace }

theorem buildOwnerPivotFlags_cost (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) :
    (buildOwnerPivotFlags G T b).cost ≤ 300 * G.n + 30 := by
  let selected := buildInitialSeparator G T b
  let marked := buildMembershipFlags selected.val.1
  let steiner := buildSteinerFlags G T b
  let network := buildTreeSearchNetwork T
  let output := pivotFlagLoop network.val.adj marked.val steiner.val.1 (List.finRange G.n)
  have hs := buildInitialSeparator_cost G T b
  have hl := buildInitialSeparator_length G T b
  have hm := buildMembershipFlags_cost selected.val.1
  have ht := buildSteinerFlags_cost G T b
  have hn := buildTreeSearchNetwork_cost T
  have he := T.card_edges G.n_pos
  have ho := pivotFlagLoop_cost network.val.adj marked.val steiner.val.1 (List.finRange G.n)
  have hsum : ((List.finRange G.n).map fun v => (network.val.adj v).length).sum ≤
      2 * T.edges.card := by
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    exact network.val.adj_size
  simp only [List.length_finRange] at ho
  change selected.cost ≤ _ at hs
  change selected.val.1.length ≤ _ at hl
  change marked.cost = _ at hm
  change steiner.cost ≤ _ at ht
  change network.cost ≤ _ at hn
  change output.cost ≤ _ at ho
  unfold buildOwnerPivotFlags
  simp only [Comp.cost,List.length_append]
  change selected.cost + marked.cost + steiner.cost + network.cost + output.cost ≤ _
  omega

end SSSP.Local
