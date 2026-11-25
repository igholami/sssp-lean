import SSSP.Local.StateGraph

namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Local.RadialParams
open scoped Classical

/-- Enumerate the at most four copies of one endpoint, without scanning other vertices. -/
noncomputable def endpointCopies {G : PosGraph} (P : RadialParams G) (v : Fin G.n) :
    List (StateVertex P) :=
  (Finset.univ.toList : List CopyKind).filterMap fun k =>
    if h : P.isValidCopy v k = true then some ⟨(v,k), h⟩ else none

theorem mem_endpointCopies {G : PosGraph} (P : RadialParams G) (v : Fin G.n)
    (z : StateVertex P) : z ∈ endpointCopies P v ↔ P.statePhys z = v := by
  classical
  rcases z with ⟨⟨w,k⟩,hz⟩
  simp only [endpointCopies, List.mem_filterMap]
  constructor
  · rintro ⟨j, _, hj⟩
    split_ifs at hj with h
    · cases hj; rfl
  · intro hw
    change w = v at hw
    subst w
    exact ⟨k, by simp, by simp only [hz, ↓reduceDIte]⟩

/-- Candidate copies incident to an original edge. Deduplication handles loops. -/
noncomputable def edgeEndpointCopies {G : PosGraph} (P : RadialParams G) (e : Fin G.m) :
    List (StateVertex P) := (endpointCopies P (G.u e) ++ endpointCopies P (G.v e)).dedup

/-- Enumerate original edges once and inspect only their endpoint copies. -/
noncomputable def scanIntrastateEdges {G : PosGraph} (P : RadialParams G) :
    List (StateVertex P × StateVertex P × Fin G.m) :=
  (List.finRange G.m).flatMap fun e =>
    (edgeEndpointCopies P e).flatMap fun x =>
      ((edgeEndpointCopies P e).filter fun y => decide (P.HasArc x y (.intrastate e))).map
        fun y => (x,y,e)

theorem mem_scanIntrastateEdges {G : PosGraph} (P : RadialParams G)
    (x y : StateVertex P) (e : Fin G.m) :
    (x,y,e) ∈ scanIntrastateEdges P ↔ P.HasArc x y (.intrastate e) := by
  classical
  simp only [scanIntrastateEdges, List.mem_flatMap, List.mem_finRange,
    List.mem_map, List.mem_filter, decide_eq_true_eq, edgeEndpointCopies,
    List.mem_dedup, List.mem_append, mem_endpointCopies]
  constructor
  · rintro ⟨e', _, x', hx', y', ⟨hy', ha⟩, heq⟩
    cases heq
    exact ha
  · intro ha
    have hs := ha.2.1
    rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨e, trivial, x, Or.inl hx.symm, y, ⟨Or.inr hy.symm,ha⟩,rfl⟩
    · exact ⟨e, trivial, x, Or.inr hy.symm, y, ⟨Or.inl hx.symm,ha⟩,rfl⟩

theorem endpointCopies_length_le {G : PosGraph} (P : RadialParams G) (v : Fin G.n) :
    (endpointCopies P v).length ≤ 4 := by
  classical
  exact (List.length_filterMap_le _ _).trans (by simp [card_copyKind])

theorem edgeEndpointCopies_length_le {G : PosGraph} (P : RadialParams G) (e : Fin G.m) :
    (edgeEndpointCopies P e).length ≤ 8 := by
  classical
  have h := (List.dedup_sublist (endpointCopies P (G.u e) ++ endpointCopies P (G.v e))).length_le
  have hu := endpointCopies_length_le P (G.u e)
  have hv := endpointCopies_length_le P (G.v e)
  simpa only [edgeEndpointCopies] using h.trans (by simpa only [List.length_append] using Nat.add_le_add hu hv)

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β)
    (k : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm] using Nat.add_le_add hx hr

/-- At most 64 endpoint-copy pairs are inspected per original edge. -/
theorem scanIntrastateEdges_length_le {G : PosGraph} (P : RadialParams G) :
    (scanIntrastateEdges P).length ≤ 64 * G.m := by
  classical
  unfold scanIntrastateEdges
  have h := flatMap_length_le (List.finRange G.m) (fun e =>
    (edgeEndpointCopies P e).flatMap fun x =>
      ((edgeEndpointCopies P e).filter fun y => decide (P.HasArc x y (.intrastate e))).map
        fun y => (x,y,e)) 64 (by
    intro e _
    have hi := flatMap_length_le (edgeEndpointCopies P e) (fun x =>
      ((edgeEndpointCopies P e).filter fun y => decide (P.HasArc x y (.intrastate e))).map
        fun y => (x,y,e)) 8 (by
      intro x _
      simpa only [List.length_map] using
        (List.length_filter_le _ (edgeEndpointCopies P e)).trans (edgeEndpointCopies_length_le P e))
    exact hi.trans (Nat.mul_le_mul_right 8 (edgeEndpointCopies_length_le P e)))
  simpa only [List.length_finRange, Nat.mul_comm] using h

/-- Partition a scanned list by its source block using one bucket update per edge. -/
noncomputable def bucketIntrastateEdges {G : PosGraph} (P : RadialParams G) :
    List (StateVertex P × StateVertex P × Fin G.m) →
      Fin P.numBlocks → List (StateVertex P × StateVertex P × Fin G.m)
  | [] => fun _ => []
  | t :: ts => Function.update (bucketIntrastateEdges P ts) (P.blockOf t.1)
      (t :: bucketIntrastateEdges P ts (P.blockOf t.1))

theorem mem_bucketIntrastateEdges {G : PosGraph} (P : RadialParams G)
    (ts : List (StateVertex P × StateVertex P × Fin G.m))
    (B : Fin P.numBlocks) (t : StateVertex P × StateVertex P × Fin G.m) :
    t ∈ bucketIntrastateEdges P ts B ↔ t ∈ ts ∧ P.blockOf t.1 = B := by
  classical
  induction ts with
  | nil => simp [bucketIntrastateEdges]
  | cons q qs ih =>
    by_cases hq : B = P.blockOf q.1
    · subst B
      simp only [bucketIntrastateEdges, Function.update_self, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨ht,hb⟩)
        · exact ⟨Or.inl rfl,rfl⟩
        · exact ⟨Or.inr ht,hb⟩
      · rintro ⟨rfl | ht,hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht,hb⟩
    · simp only [bucketIntrastateEdges, Function.update_of_ne hq, ih, List.mem_cons]
      constructor
      · rintro ⟨ht,hb⟩; exact ⟨Or.inr ht,hb⟩
      · rintro ⟨rfl | ht,hb⟩
        · exact False.elim (hq hb.symm)
        · exact ⟨ht,hb⟩

/-- Traced bucket partition: read the bucket, allocate its new list cell, and
write the updated bucket. Every result depends on the actual previous bucket. -/
noncomputable def buildIntrastateBuckets {G : PosGraph} (P : RadialParams G) :
    List (StateVertex P × StateVertex P × Fin G.m) →
      Comp (Fin P.numBlocks → List (StateVertex P × StateVertex P × Fin G.m))
  | [] => Comp.pure (fun _ => [])
  | t :: ts => Comp.bind (buildIntrastateBuckets P ts) fun buckets =>
      Comp.bind (Comp.emit .arrayRead (buckets (P.blockOf t.1))) fun old =>
        Comp.bind (Comp.emit .arrayWrite (t :: old)) fun updated =>
          Comp.emit .arrayWrite (Function.update buckets (P.blockOf t.1) updated)

@[simp] theorem buildIntrastateBuckets_val {G : PosGraph} (P : RadialParams G)
    (ts : List (StateVertex P × StateVertex P × Fin G.m)) :
    (buildIntrastateBuckets P ts).val = bucketIntrastateEdges P ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [buildIntrastateBuckets, Comp.bind_val', Comp.emit_val,
      bucketIntrastateEdges, ih]

@[simp] theorem buildIntrastateBuckets_cost {G : PosGraph} (P : RadialParams G)
    (ts : List (StateVertex P × StateVertex P × Fin G.m)) :
    (buildIntrastateBuckets P ts).cost = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [buildIntrastateBuckets, Comp.bind_cost', Comp.emit_cost, ih, List.length_cons]
    omega

theorem buildIntrastateBuckets_scan_cost_le {G : PosGraph} (P : RadialParams G) :
    (buildIntrastateBuckets P (scanIntrastateEdges P)).cost ≤ 192 * G.m := by
  rw [buildIntrastateBuckets_cost]
  have h := Nat.mul_le_mul_left 3 (scanIntrastateEdges_length_le P)
  simpa only [← Nat.mul_assoc] using h

end SSSP.Outer
