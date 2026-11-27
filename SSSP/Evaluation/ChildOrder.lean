import SSSP.Evaluation.Normalization
import SSSP.Primitives.TreeQueries
import SSSP.Primitives.SearchSelect
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Ordering the Children and Physical Gap Certificates (Section 4.2, Lemmas 4.4 & 4.5)

Given a `NormalizedHierarchy D` on `N` states and `M` arcs:
1. Computes a DFS preorder `fPre` and root-distance table `fRootDist` on the
   certified physical spanning forest `NH.F`, plus `TreeQueryIndex`es on `NH.F`
   and `NH.forest` (`O(N)` ops).
2. Classifies every light arc (`D.len e < NH.nu X` at its hierarchy LCA `X`),
   sorts children of each internal node `X` by `fPre (provRep c)`, sorts outgoing
   light arcs by `fPre (D.src e)`, and precomputes `O(1)` cyclic start indices
   for every provisional representative and incoming light arc via two-pass
   stable `countingSort` (`O(M + N)` ops).
3. Runs preorder-guided DFS on the light child DAG of every internal node `X`,
   producing:
   - Reverse finishing order `childOrder X` (topological for arcs `< nu X`).
   - Final representative `rep c` below each node `c` (`rep (leaf x) = x`).
   - Bidirectional adjacent physical walk bounds `gap X t` (`g(i, j) = g(j, i)`)
     satisfying **Lemma 4.4 (`lem:tour`)** and **Lemma 4.5 (`lem:gaps`)**:
     `∑_X ∑_t gap X t / nu X ≤ 28 * c0 * N`.
4. Computes the hierarchy-leaf DFS layout (`leafPos`, `posLeaf`, `leafLo`, `leafHi`)
   respecting `rootOrder` and `childOrder` in `O(N)` ops, bundled into
   `OrderedNormalizedHierarchy D`.
5. Exports `orderChildren : NormalizedHierarchy D → Comp (OrderedNormalizedHierarchy D)`
   with `orderChildren_cost_le : O(M + N)`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace SSSP.Evaluation

open SSSP.Model SSSP.Primitives

/-! ## Section 1: Generic Rooted-Forest Children, DFS Preorder, and Subtree Intervals -/

/-- Pure children lists of a `RootedForest k`, constructed by scanning `Fin k`. -/
private def buildForestChildren {k : ℕ} (F : RootedForest k) : Comp (Fin k → List (Fin k)) :=
  Comp.foldlM
    (fun (ch : Fin k → List (Fin k)) (u : Fin k) =>
      match F.parent u with
      | none => Comp.emit .arrayRead ch
      | some p => Comp.emitN .arrayWrite 2 (Function.update ch p (u :: ch p)))
    (fun _ => [])
    (List.finRange k)

private theorem buildForestChildren_spec {k : ℕ} (F : RootedForest k) :
    let ch := (buildForestChildren F).val
    (∀ p, (ch p).Nodup) ∧
    (∀ p u, u ∈ ch p ↔ F.parent u = some p) ∧
    (∑ p : Fin k, (ch p).length) ≤ k ∧
    (buildForestChildren F).cost ≤ 7 * k + 1 := by
  let step : (Fin k → List (Fin k)) → Fin k → Comp (Fin k → List (Fin k)) :=
    fun ch u =>
      match F.parent u with
      | none => Comp.emit .arrayRead ch
      | some p => Comp.emitN .arrayWrite 2 (Function.update ch p (u :: ch p))
  have hgen : ∀ (ls : List (Fin k)) (ch0 : Fin k → List (Fin k)),
      ls.Nodup →
      (∀ p, (ch0 p).Nodup) →
      (∀ p u, u ∈ ch0 p → u ∉ ls ∧ F.parent u = some p) →
      let ch := (Comp.foldlM step ch0 ls).val
      (∀ p, (ch p).Nodup) ∧
      (∀ p u, u ∈ ch p ↔ u ∈ ch0 p ∨ (u ∈ ls ∧ F.parent u = some p)) := by
    intro ls
    induction ls with
    | nil =>
      intro ch0 _ hnd hmem
      rw [Fold.nil_val]
      exact ⟨hnd, fun p u => by simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]⟩
    | cons x rest ih =>
      intro ch0 hnd_ls hnd0 hmem0
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd_ls
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      cases hp : F.parent x with
      | none =>
        have hstep : (step ch0 x).val = ch0 := by simp [step, hp]
        rw [hstep]
        have hrec := ih ch0 hrest_nd hnd0 (fun p u hu =>
          ⟨fun hr => (hmem0 p u hu).1 (List.mem_cons_of_mem _ hr), (hmem0 p u hu).2⟩)
        refine ⟨hrec.1, fun p u => ?_⟩
        rw [hrec.2 p u]
        constructor
        · rintro (h | ⟨hr, hpu⟩)
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ hr, hpu⟩
        · rintro (h | ⟨hm, hpu⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hm with rfl | hr
            · rw [hp] at hpu; cases hpu
            · exact Or.inr ⟨hr, hpu⟩
      | some px =>
        have hstep : (step ch0 x).val = Function.update ch0 px (x :: ch0 px) := by simp [step, hp]
        rw [hstep]
        have hx_not_ch0 : x ∉ ch0 px := fun hm => (hmem0 px x hm).1 (List.mem_cons_self ..)
        have hnd1 : ∀ p, (Function.update ch0 px (x :: ch0 px) p).Nodup := by
          intro p
          by_cases h : p = px
          · subst h; rw [Function.update_self]; exact List.nodup_cons.mpr ⟨hx_not_ch0, hnd0 p⟩
          · rw [Function.update_of_ne h]; exact hnd0 p
        have hmem1 : ∀ p u, u ∈ Function.update ch0 px (x :: ch0 px) p →
            u ∉ rest ∧ F.parent u = some p := by
          intro p u hu
          by_cases h : p = px
          · subst h; rw [Function.update_self] at hu
            rcases List.mem_cons.mp hu with rfl | hu0
            · exact ⟨hx_not, hp⟩
            · exact ⟨fun hr => (hmem0 p u hu0).1 (List.mem_cons_of_mem _ hr), (hmem0 p u hu0).2⟩
          · rw [Function.update_of_ne h] at hu
            exact ⟨fun hr => (hmem0 p u hu).1 (List.mem_cons_of_mem _ hr), (hmem0 p u hu).2⟩
        have hrec := ih _ hrest_nd hnd1 hmem1
        refine ⟨hrec.1, fun p u => ?_⟩
        rw [hrec.2 p u]
        by_cases h : p = px
        · subst h; rw [Function.update_self]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | hu0) | ⟨hr, hpu⟩)
            · exact Or.inr ⟨Or.inl rfl, hp⟩
            · exact Or.inl hu0
            · exact Or.inr ⟨Or.inr hr, hpu⟩
          · rintro (hu0 | ⟨rfl | hr, hpu⟩)
            · exact Or.inl (Or.inr hu0)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hr, hpu⟩
        · rw [Function.update_of_ne h]
          simp only [List.mem_cons]
          constructor
          · rintro (hu0 | ⟨hr, hpu⟩)
            · exact Or.inl hu0
            · exact Or.inr ⟨Or.inr hr, hpu⟩
          · rintro (hu0 | ⟨rfl | hr, hpu⟩)
            · exact Or.inl hu0
            · rw [hp] at hpu; exact absurd (Option.some.inj hpu).symm h
            · exact Or.inr ⟨hr, hpu⟩
  have hall := hgen (List.finRange k) (fun _ => []) (List.nodup_finRange k)
    (fun _ => List.nodup_nil) (fun _ _ h => by cases h)
  have hmem_iff : ∀ p u, u ∈ (buildForestChildren F).val p ↔ F.parent u = some p := by
    intro p u
    have := hall.2 p u
    simpa [buildForestChildren, List.mem_finRange] using this
  have hsum : (∑ p : Fin k, ((buildForestChildren F).val p).length) ≤ k := by
    have hcard : ∀ p : Fin k, ((buildForestChildren F).val p).length =
        (Finset.univ.filter fun u : Fin k => F.parent u = some p).card := by
      intro p
      change ((Comp.foldlM step (fun _ => []) (List.finRange k)).val p).length = _
      rw [← List.toFinset_card_of_nodup (hall.1 p)]
      congr 1; ext u; simp [← hmem_iff, buildForestChildren, step]
    simp_rw [hcard]
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun p => Finset.univ.filter fun u : Fin k => F.parent u = some p) := by
      intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact hne (Option.some.inj h2.2)
    rw [← Finset.card_biUnion hpair]
    calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by simp
  have hcost : (buildForestChildren F).cost ≤ 7 * k + 1 := by
    have h := Comp.foldlM_cost_le step 2
      (fun ch u => by dsimp only [step]; cases F.parent u <;> simp)
      (fun _ => []) (List.finRange k)
    simpa [buildForestChildren, List.length_finRange] using h
  exact ⟨hall.1, hmem_iff, hsum, hcost⟩

/-- Pure DFS preorder traversal of a subtree of `F` with fuel `rem`. -/
private def forestSubtreeOrder {k : ℕ} (ch : Fin k → List (Fin k)) : ℕ → Fin k → List (Fin k)
  | 0, u => [u]
  | rem + 1, u => u :: (ch u).flatMap (forestSubtreeOrder ch rem)

private theorem forestSubtreeOrder_succ {k : ℕ} (ch : Fin k → List (Fin k)) (rem : ℕ) (u : Fin k) :
    forestSubtreeOrder ch (rem + 1) u = u :: (ch u).flatMap (forestSubtreeOrder ch rem) := rfl

/-- Pure full forest DFS preorder over a list of roots. -/
private def forestFullOrder {k : ℕ} (roots : List (Fin k)) (ch : Fin k → List (Fin k)) :
    List (Fin k) :=
  roots.flatMap (forestSubtreeOrder ch k)

/-- Traced accumulator DFS building `(forestSubtreeOrder ch rem u).reverse ++ acc`. -/
private def forestDfsAcc {k : ℕ} (ch : Fin k → List (Fin k)) :
    ℕ → Fin k → List (Fin k) → Comp (List (Fin k))
  | 0, u, acc => Comp.emit .arrayWrite (u :: acc)
  | rem + 1, u, acc =>
    Comp.bind (Comp.emit .arrayWrite (u :: acc)) fun acc1 =>
      Comp.foldlM (fun a c => forestDfsAcc ch rem c a) acc1 (ch u)

/-- Traced full forest DFS preorder returning `forestFullOrder roots ch` in `O(k)` ops. -/
private def forestDfsOrder {k : ℕ} (roots : List (Fin k)) (ch : Fin k → List (Fin k)) :
    Comp (List (Fin k)) :=
  Comp.bind (Comp.foldlM (fun acc r => forestDfsAcc ch k r acc) [] roots) fun rev =>
    reverseComp rev

private theorem forestDfsAcc_spec {k : ℕ} (ch : Fin k → List (Fin k)) :
    ∀ (rem : ℕ) (u : Fin k) (acc : List (Fin k)),
      (forestDfsAcc ch rem u acc).val = (forestSubtreeOrder ch rem u).reverse ++ acc ∧
      (forestDfsAcc ch rem u acc).cost + 5 ≤ 7 * (forestSubtreeOrder ch rem u).length := by
  intro rem
  induction rem with
  | zero =>
    intro u acc
    simp [forestDfsAcc, forestSubtreeOrder]
  | succ rem ih =>
    intro u acc
    have hfold : ∀ (cs : List (Fin k)) (a : List (Fin k)),
        (Comp.foldlM (fun acc' c => forestDfsAcc ch rem c acc') a cs).val =
          (cs.flatMap (forestSubtreeOrder ch rem)).reverse ++ a ∧
        (Comp.foldlM (fun acc' c => forestDfsAcc ch rem c acc') a cs).cost ≤
          7 * (cs.flatMap (forestSubtreeOrder ch rem)).length + 1 := by
      intro cs
      induction cs with
      | nil => intro a; simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]
      | cons c rest ihc =>
        intro a
        simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.flatMap_cons,
          List.reverse_append, List.length_append]
        have h1 := ih c a
        have h2 := ihc (forestDfsAcc ch rem c a).val
        rw [h1.1] at h2
        rw [h1.1]
        exact ⟨by rw [h2.1, List.append_assoc], by omega⟩
    simp only [forestDfsAcc, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
      forestSubtreeOrder, List.reverse_cons, List.length_cons]
    have hf := hfold (ch u) (u :: acc)
    exact ⟨by rw [hf.1, List.append_assoc]; rfl, by omega⟩

private theorem forestDfsOrder_spec {k : ℕ} (roots : List (Fin k)) (ch : Fin k → List (Fin k)) :
    (forestDfsOrder roots ch).val = forestFullOrder roots ch ∧
    (forestDfsOrder roots ch).cost ≤ 8 * (forestFullOrder roots ch).length + 1 := by
  have hfold : ∀ (rs : List (Fin k)) (a : List (Fin k)),
      (Comp.foldlM (fun acc r => forestDfsAcc ch k r acc) a rs).val =
        (rs.flatMap (forestSubtreeOrder ch k)).reverse ++ a ∧
      (Comp.foldlM (fun acc r => forestDfsAcc ch k r acc) a rs).cost ≤
        7 * (rs.flatMap (forestSubtreeOrder ch k)).length + 1 := by
    intro rs
    induction rs with
    | nil => intro a; simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]
    | cons r rest ihr =>
      intro a
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.flatMap_cons,
        List.reverse_append, List.length_append]
      have h1 := forestDfsAcc_spec ch k r a
      have h2 := ihr (forestDfsAcc ch k r a).val
      rw [h1.1] at h2
      rw [h1.1]
      exact ⟨by rw [h2.1, List.append_assoc], by omega⟩
  have hf := hfold roots []
  simp only [forestDfsOrder, Comp.bind_val', Comp.bind_cost', reverseComp, Comp.emitN_val,
    Comp.emitN_cost, forestFullOrder]
  rw [hf.1, List.append_nil, List.reverse_reverse, List.length_reverse]
  exact ⟨rfl, by omega⟩

private theorem forestSubtreeOrder_mem {k : ℕ} (F : RootedForest k) (ch : Fin k → List (Fin k))
    (hch_mem : ∀ p c, c ∈ ch p ↔ F.parent c = some p) :
    ∀ (rem : ℕ) (u v : Fin k), k - F.depth u ≤ rem →
      (v ∈ forestSubtreeOrder ch rem u ↔ F.IsAncestor u v) := by
  intro rem
  induction rem with
  | zero =>
    intro u v hrem
    have hlt := F.depth_lt u; omega
  | succ rem ih =>
    intro u v hrem
    simp only [forestSubtreeOrder, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨c, hc, hvc⟩)
      · exact F.isAncestor_refl v
      · have hpc : F.parent c = some u := (hch_mem u c).mp hc
        have hdc : F.depth c = F.depth u + 1 := F.depth_parent c u hpc
        have hcv : F.IsAncestor c v := (ih c v (by omega)).mp hvc
        exact F.isAncestor_trans (F.isAncestor_parent hpc) hcv
    · intro huv
      by_cases heq : v = u
      · exact Or.inl heq
      · right
        have hdu_lt : F.depth u < F.depth v := by
          rcases lt_or_eq_of_le huv.1 with h | h
          · exact h
          · exfalso; apply heq
            have := huv.2; rw [h, F.ancestorAt_depth] at this; exact this
        let c := F.ancestorAt v (F.depth u + 1)
        have hcv : F.IsAncestor c v := F.isAncestor_ancestorAt (by omega)
        have hdc : F.depth c = F.depth u + 1 := F.depth_ancestorAt (by omega)
        have hpc : F.parent c = some u := by
          cases hp : F.parent c with
          | none => have := F.depth_root c hp; omega
          | some p =>
            have hdp : F.depth p = F.depth u := by have := F.depth_parent c p hp; omega
            have hpu : F.IsAncestor p v := F.isAncestor_trans (F.isAncestor_parent hp) hcv
            have hpeq : p = u := F.isAncestor_of_eq_depth hpu huv hdp
            rw [hpeq]
        exact ⟨c, (hch_mem u c).mpr hpc, (ih c v (by omega)).mpr hcv⟩

private theorem forestSubtreeOrder_nodup {k : ℕ} (F : RootedForest k) (ch : Fin k → List (Fin k))
    (hch_nd : ∀ p, (ch p).Nodup) (hch_mem : ∀ p c, c ∈ ch p ↔ F.parent c = some p) :
    ∀ (rem : ℕ) (u : Fin k), k - F.depth u ≤ rem → (forestSubtreeOrder ch rem u).Nodup := by
  intro rem
  induction rem with
  | zero => intro u hrem; have := F.depth_lt u; omega
  | succ rem ih =>
    intro u hrem
    simp only [forestSubtreeOrder, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨c, hc, huc⟩ := List.mem_flatMap.mp hm
      have hpc := (hch_mem u c).mp hc
      have hdc := F.depth_parent c u hpc
      have hanc := (forestSubtreeOrder_mem F ch hch_mem rem c u (by omega)).mp huc
      have := hanc.1; omega
    · rw [List.nodup_flatMap]
      refine ⟨fun c hc => ih c (by have := F.depth_parent c u ((hch_mem u c).mp hc); omega), ?_⟩
      refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ (hch_nd u)
      intro c1 c2 hc1 hc2 hne
      dsimp only [Function.onFun]; rw [List.disjoint_left]
      intro v hv1 hv2
      have hp1 := (hch_mem u c1).mp hc1
      have hp2 := (hch_mem u c2).mp hc2
      have hd1 := F.depth_parent c1 u hp1
      have hd2 := F.depth_parent c2 u hp2
      have ha1 := (forestSubtreeOrder_mem F ch hch_mem rem c1 v (by omega)).mp hv1
      have ha2 := (forestSubtreeOrder_mem F ch hch_mem rem c2 v (by omega)).mp hv2
      exact hne (F.isAncestor_of_eq_depth ha1 ha2 (by omega))

private theorem forestSubtreeOrder_eq_of_ge {k : ℕ} (F : RootedForest k) (ch : Fin k → List (Fin k))
    (hch_mem : ∀ p c, c ∈ ch p ↔ F.parent c = some p) :
    ∀ (r1 r2 : ℕ) (u : Fin k), k - F.depth u ≤ r1 → k - F.depth u ≤ r2 →
      forestSubtreeOrder ch r1 u = forestSubtreeOrder ch r2 u := by
  intro r1
  induction r1 with
  | zero => intro r2 u h1 _; have := F.depth_lt u; omega
  | succ r1 ih =>
    intro r2 u h1 h2
    cases r2 with
    | zero => have := F.depth_lt u; omega
    | succ r2 =>
      simp only [forestSubtreeOrder]
      congr 1
      apply List.flatMap_congr
      intro c hc
      have hdc := F.depth_parent c u ((hch_mem u c).mp hc)
      exact ih r2 c (by omega) (by omega)

private theorem forestSubtreeOrder_slice {k : ℕ} (F : RootedForest k) (ch : Fin k → List (Fin k))
    (hch_mem : ∀ p c, c ∈ ch p ↔ F.parent c = some p) :
    ∀ (rem : ℕ) (u v : Fin k), k - F.depth u ≤ rem → F.IsAncestor u v →
      ∃ pre suff : List (Fin k),
        forestSubtreeOrder ch rem u = pre ++ forestSubtreeOrder ch k v ++ suff := by
  intro rem
  induction rem with
  | zero => intro u v hrem _; have := F.depth_lt u; omega
  | succ rem ih =>
    intro u v hrem huv
    by_cases heq : v = u
    · subst heq
      refine ⟨[], [], ?_⟩
      simp only [List.nil_append, List.append_nil]
      exact forestSubtreeOrder_eq_of_ge F ch hch_mem (rem + 1) k v hrem (by omega)
    · have hmem : v ∈ (ch u).flatMap (forestSubtreeOrder ch rem) := by
        have h := (forestSubtreeOrder_mem F ch hch_mem (rem + 1) u v hrem).mpr huv
        simp only [forestSubtreeOrder, List.mem_cons] at h
        exact h.resolve_left heq
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hmem
      have hpc := (hch_mem u c).mp hc
      have hdc := F.depth_parent c u hpc
      have hcv : F.IsAncestor c v := (forestSubtreeOrder_mem F ch hch_mem rem c v (by omega)).mp hvc
      obtain ⟨p1, s1, hcs⟩ := ih c v (by omega) hcv
      obtain ⟨l1, l2, hch_eq⟩ := List.append_of_mem hc
      refine ⟨u :: l1.flatMap (forestSubtreeOrder ch rem) ++ p1,
        s1 ++ l2.flatMap (forestSubtreeOrder ch rem), ?_⟩
      simp only [forestSubtreeOrder, hch_eq, List.flatMap_append, List.flatMap_cons, hcs,
        List.cons_append, List.append_assoc]

private theorem forestFullOrder_spec {k : ℕ} (F : RootedForest k)
    (roots : List (Fin k)) (ch : Fin k → List (Fin k))
    (hr_nd : roots.Nodup) (hr_mem : ∀ r, r ∈ roots ↔ F.parent r = none)
    (hch_nd : ∀ p, (ch p).Nodup) (hch_mem : ∀ p c, c ∈ ch p ↔ F.parent c = some p) :
    let ord := forestFullOrder roots ch
    ord.Nodup ∧
    ord.Perm (List.finRange k) ∧
    (∀ u : Fin k, ∃ pre suff : List (Fin k),
      ord = pre ++ forestSubtreeOrder ch k u ++ suff) ∧
    (∀ u p : Fin k, F.parent u = some p → ord.idxOf p < ord.idxOf u) := by
  intro ord
  have hnd : ord.Nodup := by
    dsimp only [ord, forestFullOrder]
    rw [List.nodup_flatMap]
    refine ⟨fun r hr => forestSubtreeOrder_nodup F ch hch_nd hch_mem k r (by omega), ?_⟩
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ hr_nd
    intro r1 r2 hr1 hr2 hne
    dsimp only [Function.onFun]; rw [List.disjoint_left]
    intro v hv1 hv2
    have ha1 := (forestSubtreeOrder_mem F ch hch_mem k r1 v (by omega)).mp hv1
    have ha2 := (forestSubtreeOrder_mem F ch hch_mem k r2 v (by omega)).mp hv2
    have hd1 := F.depth_root r1 ((hr_mem r1).mp hr1)
    have hd2 := F.depth_root r2 ((hr_mem r2).mp hr2)
    exact hne (F.isAncestor_of_eq_depth ha1 ha2 (by omega))
  have hall : ∀ v : Fin k, v ∈ ord := by
    intro v
    dsimp only [ord, forestFullOrder]
    rw [List.mem_flatMap]
    refine ⟨F.rootOf v, (hr_mem _).mpr (F.parent_rootOf v), ?_⟩
    exact (forestSubtreeOrder_mem F ch hch_mem k (F.rootOf v) v (by omega)).mpr (F.isAncestor_rootOf v)
  have hperm : ord.Perm (List.finRange k) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange k)).mpr (fun v => by simp [hall v])
  have hslice : ∀ u : Fin k, ∃ pre suff : List (Fin k),
      ord = pre ++ forestSubtreeOrder ch k u ++ suff := by
    intro u
    have hr_in : F.rootOf u ∈ roots := (hr_mem _).mpr (F.parent_rootOf u)
    obtain ⟨l1, l2, hr_eq⟩ := List.append_of_mem hr_in
    obtain ⟨p1, s1, hsub⟩ := forestSubtreeOrder_slice F ch hch_mem k (F.rootOf u) u (by omega)
      (F.isAncestor_rootOf u)
    refine ⟨l1.flatMap (forestSubtreeOrder ch k) ++ p1,
      s1 ++ l2.flatMap (forestSubtreeOrder ch k), ?_⟩
    dsimp only [ord, forestFullOrder]
    rw [hr_eq, List.flatMap_append, List.flatMap_cons, hsub]
    simp only [List.append_assoc]
  have hpar_lt : ∀ u p : Fin k, F.parent u = some p → ord.idxOf p < ord.idxOf u := by
    intro u p hp
    obtain ⟨pre, suff, hord_eq⟩ := hslice p
    have hk_pos : 0 < k := by have := p.isLt; omega
    have hsub_cons : ∃ tl, forestSubtreeOrder ch k p = p :: tl ∧ u ∈ tl := by
      have hfeq : forestSubtreeOrder ch k p = forestSubtreeOrder ch ((k - 1) + 1) p := by congr 1; omega
      refine ⟨(ch p).flatMap (forestSubtreeOrder ch (k - 1)), ?_, List.mem_flatMap.mpr ?_⟩
      · rw [hfeq, forestSubtreeOrder_succ]
      · refine ⟨u, (hch_mem p u).mpr hp, ?_⟩
        have hdu := F.depth_parent u p hp
        exact (forestSubtreeOrder_mem F ch hch_mem (k - 1) u u (by omega)).mpr (F.isAncestor_refl u)
    obtain ⟨tl, hsub_eq, hu_tl⟩ := hsub_cons
    rw [hsub_eq, List.append_assoc] at hord_eq
    have hnd' := hnd
    rw [hord_eq] at hnd'
    have hp_not_pre : p ∉ pre := by
      intro hmem
      have := (List.nodup_append.mp hnd').2.2 p hmem p (by simp)
      exact this rfl
    have hu_not_pre : u ∉ pre := by
      intro hmem
      have := (List.nodup_append.mp hnd').2.2 u hmem u (by simp [hu_tl])
      exact this rfl
    have hpu_ne : u ≠ p := by
      intro h; subst h; have := F.depth_parent u u hp; omega
    have hidx_p : ord.idxOf p = pre.length := by
      rw [hord_eq, List.idxOf_append_of_notMem hp_not_pre]
      simp [List.idxOf_cons_self]
    have hidx_u : pre.length + 1 ≤ ord.idxOf u := by
      rw [hord_eq, List.idxOf_append_of_notMem hu_not_pre, List.cons_append,
        List.idxOf_cons_ne _ (Ne.symm hpu_ne)]
      omega
    omega
  exact ⟨hnd, hperm, hslice, hpar_lt⟩

/-- Helper: build `idx : Fin k → ℕ` mapping `ls[j] ↦ j` in `ls.length` ops. -/
private def buildPosMap {k : ℕ} (f : Fin k → ℕ) (idx : ℕ) : List (Fin k) → Comp (Fin k → ℕ)
  | [] => Comp.pure f
  | u :: rest =>
    Comp.bind (Comp.emit .arrayWrite (Function.update f u idx)) fun f' =>
      buildPosMap f' (idx + 1) rest

private theorem buildPosMap_spec {k : ℕ} (f : Fin k → ℕ) (idx : ℕ) (ls : List (Fin k))
    (hnd : ls.Nodup) :
    (∀ (j : ℕ) (hj : j < ls.length), (buildPosMap f idx ls).val (ls[j]'hj) = idx + j) ∧
    (∀ u ∉ ls, (buildPosMap f idx ls).val u = f u) ∧
    (buildPosMap f idx ls).cost = ls.length := by
  induction ls generalizing f idx with
  | nil => simp [buildPosMap]
  | cons x rest ih =>
    obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hrec := ih (Function.update f x idx) (idx + 1) hrest_nd
    simp only [buildPosMap, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
      List.length_cons]
    refine ⟨?_, ?_, by omega⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, add_zero]
        rw [hrec.2.1 x hx_not, Function.update_self]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        rw [hrec.1 j' (by omega)]; omega
    · intro u hu
      have hux : u ≠ x := fun h => hu (h ▸ List.mem_cons_self ..)
      have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hrec.2.1 u hur, Function.update_of_ne hux]

private theorem idxOf_eq_of_slice {α : Type*} [DecidableEq α]
    {ord pre sub suff : List α} (heq : ord = pre ++ sub ++ suff) (hnd : ord.Nodup) :
    ∀ x ∈ sub, pre.length ≤ ord.idxOf x ∧ ord.idxOf x < pre.length + sub.length := by
  intro x hx
  have hnd' := hnd; rw [heq, List.append_assoc] at hnd'
  have hx_not_pre : x ∉ pre := by
    intro hp
    have := (List.nodup_append.mp hnd').2.2 x hp x (by simp [hx])
    exact this rfl
  rw [heq, List.append_assoc, List.idxOf_append_of_notMem hx_not_pre]
  have h1 : (sub ++ suff).idxOf x = sub.idxOf x := List.idxOf_append_of_mem hx
  rw [h1]
  have h2 : sub.idxOf x < sub.length := List.idxOf_lt_length_iff.mpr hx
  omega

private theorem mem_of_idxOf_in_slice {α : Type*} [DecidableEq α]
    {ord pre sub suff : List α} (heq : ord = pre ++ sub ++ suff)
    {x : α} (hmem : x ∈ ord) (h1 : pre.length ≤ ord.idxOf x)
    (h2 : ord.idxOf x < pre.length + sub.length) :
    x ∈ sub := by
  have hlt : ord.idxOf x < ord.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : ord[ord.idxOf x]'hlt = x := List.getElem_idxOf hlt
  rw [← hget]
  have hget' : ord[ord.idxOf x]'hlt = sub[ord.idxOf x - pre.length]'(by omega) := by
    have hlen1 : pre.length ≤ ord.idxOf x := h1
    have hlen2 : ord.idxOf x < (pre ++ sub).length := by simp; omega
    have hcast : ord[ord.idxOf x]'hlt = (pre ++ sub ++ suff)[ord.idxOf x]'(by rw [← heq]; exact hlt) := by
      congr 1
    rw [hcast, List.getElem_append_left hlen2, List.getElem_append_right hlen1]
  rw [hget']
  exact List.getElem_mem _

/-! ## Section 2: `F`-Root Distances, Exact `fDist`, and the Cyclic Preorder Tour Bound -/

/-- Pure specification of root-to-vertex weight sum in `NH.F`. -/
private noncomputable def fRootDistSpec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (x : Fin D.N) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z x ∧ NH.F.parent z ≠ none),
    NH.fWeight z

private theorem fRootDistSpec_root {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) {x : Fin D.N} (hx : NH.F.parent x = none) :
    fRootDistSpec NH x = 0 := by
  unfold fRootDistSpec
  apply Finset.sum_eq_zero
  intro z hz
  have hza := (Finset.mem_filter.mp hz).2.1
  have hzp := (Finset.mem_filter.mp hz).2.2
  have hdx : NH.F.depth x = 0 := NH.F.depth_root x hx
  have hdz : NH.F.depth z = 0 := by have := hza.1; omega
  have hzx : z = x := by
    have := hza.2; rw [hdz, ← hdx, NH.F.ancestorAt_depth] at this; exact this.symm
  rw [hzx] at hzp; exact absurd hx hzp

private theorem fRootDistSpec_parent {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) {x p : Fin D.N} (hp : NH.F.parent x = some p) :
    fRootDistSpec NH x = fRootDistSpec NH p + NH.fWeight x := by
  unfold fRootDistSpec
  set Sx := Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z x ∧ NH.F.parent z ≠ none)
  set Sp := Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z p ∧ NH.F.parent z ≠ none)
  have hx_not : x ∉ Sp := by
    intro hm
    have hanc := (Finset.mem_filter.mp hm).2.1
    have := NH.F.depth_parent x p hp
    have := hanc.1; omega
  have heq : Sx = insert x Sp := by
    ext z
    simp only [Sx, Sp, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzx, hzp⟩
      by_cases h : z = x
      · exact Or.inl h
      · exact Or.inr ⟨NH.F.isAncestor_of_parent_ne hp hzx h, hzp⟩
    · rintro (rfl | ⟨hzp, hzpar⟩)
      · exact ⟨NH.F.isAncestor_refl _, by simp [hp]⟩
      · exact ⟨NH.F.isAncestor_trans hzp (NH.F.isAncestor_parent hp), hzpar⟩
  rw [heq, Finset.sum_insert hx_not, add_comm]

/-- Traced computation of `fRootDist` in one top-down pass over `fOrder`. -/
private noncomputable def computeFRootDist {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fOrder : List (Fin D.N)) : Comp (Fin D.N → ℝ) :=
  Comp.foldlM
    (fun (dist : Fin D.N → ℝ) (x : Fin D.N) =>
      match NH.F.parent x with
      | none => Comp.emitN .arrayWrite 2 (Function.update dist x 0)
      | some p =>
        Comp.bind (Comp.realAdd (dist p) (NH.fWeight x)) fun v =>
          Comp.emitN .arrayWrite 2 (Function.update dist x v))
    (fun _ => 0)
    fOrder

private theorem computeFRootDist_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fOrder : List (Fin D.N))
    (hperm : fOrder.Perm (List.finRange D.N))
    (hpar : ∀ x p, NH.F.parent x = some p → fOrder.idxOf p < fOrder.idxOf x) :
    (computeFRootDist NH fOrder).val = fRootDistSpec NH ∧
    (computeFRootDist NH fOrder).cost ≤ 8 * D.N + 1 := by
  have hnd : fOrder.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange D.N)
  have hpar_list : ∀ (ls : List (Fin D.N)), ls.Nodup →
      (∀ x p, x ∈ ls → NH.F.parent x = some p → p ∈ ls → ls.idxOf p < ls.idxOf x) →
      ∀ (dist : Fin D.N → ℝ),
      (∀ y, y ∉ ls → dist y = fRootDistSpec NH y) →
      ∀ z, (Comp.foldlM
        (fun (d : Fin D.N → ℝ) (x : Fin D.N) =>
          match NH.F.parent x with
          | none => Comp.emitN .arrayWrite 2 (Function.update d x 0)
          | some p =>
            Comp.bind (Comp.realAdd (d p) (NH.fWeight x)) fun v =>
              Comp.emitN .arrayWrite 2 (Function.update d x v)) dist ls).val z = fRootDistSpec NH z := by
    intro ls
    induction ls with
    | nil => intro _ _ dist h z; rw [Fold.nil_val]; exact h z (by simp)
    | cons x rest ih =>
      intro hnd' hord' dist hnot z
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd'
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      apply ih hrest_nd
      · intro a p ha hp hpr
        have hlt := hord' a p (List.mem_cons_of_mem _ ha) hp (List.mem_cons_of_mem _ hpr)
        have hax : a ≠ x := fun h => hx_not (h ▸ ha)
        have hpx : p ≠ x := fun h => hx_not (h ▸ hpr)
        rw [List.idxOf_cons_ne _ hpx.symm, List.idxOf_cons_ne _ hax.symm] at hlt
        omega
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          cases hp : NH.F.parent y with
          | none =>
            simp only [Comp.emitN_val, Function.update_self]
            exact (fRootDistSpec_root NH hp).symm
          | some p =>
            simp only [Comp.bind_val', Comp.realAdd_val, Comp.emitN_val, Function.update_self]
            have hp_not : p ∉ y :: rest := by
              intro hm
              have hlt := hord' y p (List.mem_cons_self ..) hp hm
              rw [List.idxOf_cons_self] at hlt; omega
            rw [hnot p hp_not, fRootDistSpec_parent NH hp]
        · have hyn : y ∉ x :: rest := fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hyx rfl
            · exact hy hr
          cases NH.F.parent x with
          | none => simp [Function.update_of_ne hyx, hnot y hyn]
          | some p => simp [Function.update_of_ne hyx, hnot y hyn]
  have hval : (computeFRootDist NH fOrder).val = fRootDistSpec NH := by
    funext z
    exact hpar_list fOrder hnd (fun x p _ hp _ => hpar x p hp) (fun _ => 0)
      (fun y hy => absurd (hperm.mem_iff.mpr (List.mem_finRange y)) hy) z
  have hcost : (computeFRootDist NH fOrder).cost ≤ 8 * D.N + 1 := by
    have h := Comp.foldlM_cost_le
      (fun (d : Fin D.N → ℝ) (x : Fin D.N) =>
        match NH.F.parent x with
        | none => Comp.emitN .arrayWrite 2 (Function.update d x 0)
        | some p =>
          Comp.bind (Comp.realAdd (d p) (NH.fWeight x)) fun v =>
            Comp.emitN .arrayWrite 2 (Function.update d x v))
      3 (fun d x => by cases NH.F.parent x <;> simp)
      (fun _ => 0) fOrder
    rw [hperm.length_eq, List.length_finRange] at h; exact h
  exact ⟨hval, hcost⟩

/-- Mathematical `F`-distance between `x` and `y` (`0` if in different `F`-trees). -/
private noncomputable def fDist {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (x y : Fin D.N) : ℝ :=
  match NH.F.lca x y with
  | none => 0
  | some w => (fRootDistSpec NH x - fRootDistSpec NH w) + (fRootDistSpec NH y - fRootDistSpec NH w)

/-- Traced `O(1)` `F`-distance query using `TreeQueryIndex` + `SignedReal`. -/
private noncomputable def fDistComp {phys : Multigraph} {D : StateGraph phys}
    {NH : NormalizedHierarchy D} (fIdx : TreeQueryIndex NH.F) (fRootDist : Fin D.N → ℝ)
    (x y : Fin D.N) : Comp ℝ :=
  Comp.bind (fIdx.queryLCA x y) fun ow =>
    match ow with
    | none => Comp.emit .realZero 0
    | some w =>
      Comp.bind (Comp.signedAdd (fRootDist x, fRootDist w) (fRootDist y, fRootDist w)) fun s =>
        Comp.pure s.val

private theorem fDistComp_spec {phys : Multigraph} {D : StateGraph phys}
    {NH : NormalizedHierarchy D} (fIdx : TreeQueryIndex NH.F)
    (x y : Fin D.N) :
    (fDistComp fIdx (fRootDistSpec NH) x y).val = fDist NH x y ∧
    (fDistComp fIdx (fRootDistSpec NH) x y).cost ≤ 22 * treeQueryOverhead := by
  have hκpos := treeQueryOverhead_pos
  unfold fDistComp fDist
  simp only [Comp.bind_val', Comp.bind_cost', fIdx.queryLCA_val]
  have hq := fIdx.queryLCA_cost_le x y
  cases NH.F.lca x y with
  | none => simp; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
  | some w =>
    have hs := Comp.signedAdd_val (fRootDistSpec NH x, fRootDistSpec NH w) (fRootDistSpec NH y, fRootDistSpec NH w)
    simp only [Comp.SignedReal.val] at hs
    simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, Comp.signedAdd_cost]
    exact ⟨hs, by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])⟩

private theorem fRootDistSpec_sub_eq {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) {w x : Fin D.N} (hwx : NH.F.IsAncestor w x) :
    fRootDistSpec NH x - fRootDistSpec NH w =
      ∑ z ∈ Finset.univ.filter (fun z : Fin D.N =>
        NH.F.IsAncestor z x ∧ ¬ NH.F.IsAncestor z w), NH.fWeight z := by
  unfold fRootDistSpec
  set Sx := Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z x ∧ NH.F.parent z ≠ none)
  set Sw := Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z w ∧ NH.F.parent z ≠ none)
  set Sd := Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z x ∧ ¬ NH.F.IsAncestor z w)
  have hsub : Sw ⊆ Sx := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, NH.F.isAncestor_trans h.1 hwx, h.2⟩
  have hsdiff : Sx \ Sw = Sd := by
    ext z
    simp only [Sx, Sw, Sd, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hzx, hzp⟩, hnot⟩
      refine ⟨hzx, fun hzw => hnot ⟨hzw, hzp⟩⟩
    · rintro ⟨hzx, hnzw⟩
      refine ⟨⟨hzx, ?_⟩, fun ⟨hzw, _⟩ => hnzw hzw⟩
      intro hp0
      have hdz : NH.F.depth z = 0 := NH.F.depth_root z hp0
      have hrz : NH.F.rootOf x = z := by
        have h1 := NH.F.isAncestor_rootOf x
        exact NH.F.isAncestor_of_eq_depth h1 hzx (by rw [NH.F.depth_rootOf, hdz])
      have hrw : NH.F.rootOf w = z := by
        rw [← hrz]; exact (NH.F.rootOf_eq_of_isAncestor hwx).symm
      apply hnzw
      rw [← hrw]; exact NH.F.isAncestor_rootOf w
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

private theorem fDist_nonneg {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (x y : Fin D.N) : 0 ≤ fDist NH x y := by
  unfold fDist
  cases hl : NH.F.lca x y with
  | none => exact le_refl 0
  | some w =>
    dsimp only
    have ⟨hwx, hwy⟩ := NH.F.lca_is_common_ancestor hl
    rw [fRootDistSpec_sub_eq NH hwx, fRootDistSpec_sub_eq NH hwy]
    exact add_nonneg (Finset.sum_nonneg fun z _ => NH.fWeight_nonneg z)
      (Finset.sum_nonneg fun z _ => NH.fWeight_nonneg z)

private theorem phys_dist_le_anc_diff {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    ∀ (t : ℕ) (x : Fin D.N),
      phys.dist (D.proj (NH.F.ancestorUp x t)) (D.proj x) ≤
        ((fRootDistSpec NH x - fRootDistSpec NH (NH.F.ancestorUp x t) : ℝ) : WithTop ℝ) := by
  intro t
  induction t with
  | zero =>
    intro x
    simp only [RootedForest.ancestorUp_zero, sub_self, WithTop.coe_zero]
    rw [phys.dist_self]; exact le_refl _
  | succ t ih =>
    intro x
    cases hp : NH.F.parent x with
    | none =>
      rw [NH.F.ancestorUp_root hp (t + 1), sub_self]
      simp [phys.dist_self]
    | some p =>
      rw [NH.F.ancestorUp_parent hp, fRootDistSpec_parent NH hp]
      have h1 := ih p
      have h2 : phys.dist (D.proj p) (D.proj x) ≤ (NH.fWeight x : WithTop ℝ) := by
        rw [phys.dist_comm]; exact NH.fWeight_certified x p hp
      have htri := phys.dist_triangle (D.proj (NH.F.ancestorUp p t)) (D.proj p) (D.proj x)
      refine htri.trans ((add_le_add h1 h2).trans ?_)
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)

private theorem phys_dist_le_fDist {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) {x y w : Fin D.N} (hl : NH.F.lca x y = some w) :
    phys.dist (D.proj x) (D.proj y) ≤ (fDist NH x y : WithTop ℝ) := by
  unfold fDist; rw [hl]
  have ⟨hwx, hwy⟩ := NH.F.lca_is_common_ancestor hl
  have h1 : phys.dist (D.proj x) (D.proj w) ≤
      ((fRootDistSpec NH x - fRootDistSpec NH w : ℝ) : WithTop ℝ) := by
    rw [phys.dist_comm, ← hwx.2]
    exact phys_dist_le_anc_diff NH (NH.F.depth x - NH.F.depth w) x
  have h2 : phys.dist (D.proj w) (D.proj y) ≤
      ((fRootDistSpec NH y - fRootDistSpec NH w : ℝ) : WithTop ℝ) := by
    rw [← hwy.2]
    exact phys_dist_le_anc_diff NH (NH.F.depth y - NH.F.depth w) y
  refine (phys.dist_triangle (D.proj x) (D.proj w) (D.proj y)).trans ?_
  rw [WithTop.coe_add]
  exact add_le_add h1 h2

/-- Indicator-sum formula for `fDist` inside any connected `F`-subtree `T` with root `r`. -/
private theorem fDist_eq_sum_indicator {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D)
    (T : Finset (Fin D.N)) (r : Fin D.N)
    (hroot : ∀ x ∈ T, NH.F.IsAncestor r x)
    (hclosed : ∀ x ∈ T, x ≠ r → ∀ p, NH.F.parent x = some p → p ∈ T)
    {x y : Fin D.N} (hx : x ∈ T) (hy : y ∈ T) :
    (∃ w, NH.F.lca x y = some w) ∧
    fDist NH x y = ∑ z ∈ T.erase r,
      if (decide (NH.F.IsAncestor z x) ≠ decide (NH.F.IsAncestor z y)) then NH.fWeight z else 0 := by
  have hsame : NH.F.sameComponent x y :=
    (NH.F.sameComponent_iff_exists_common x y).mpr ⟨r, hroot x hx, hroot y hy⟩
  have hl_ne : NH.F.lca x y ≠ none := fun h => ((NH.F.lca_eq_none_iff x y).mp h) hsame
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hl_ne
  refine ⟨⟨w, hw⟩, ?_⟩
  have ⟨hwx, hwy⟩ := NH.F.lca_is_common_ancestor hw
  have hanc_in_T : ∀ z u, u ∈ T → NH.F.IsAncestor z u → NH.F.IsAncestor r z → z ∈ T := by
    intro z u hu hzu hrz
    have hgen : ∀ (d : ℕ) (a : Fin D.N), NH.F.depth a - NH.F.depth z = d →
        a ∈ T → NH.F.IsAncestor z a → z ∈ T := by
      intro d
      induction d with
      | zero =>
        intro a hd ha hza
        have hdeq : NH.F.depth z = NH.F.depth a := by have := hza.1; omega
        have heq : z = a := by
          have := hza.2; rw [hdeq, NH.F.ancestorAt_depth] at this; exact this.symm
        rwa [heq]
      | succ d ih =>
        intro a hd ha hza
        have hne : a ≠ r := by
          intro h; subst h
          have h1 := hrz.1; have h2 := hza.1; omega
        cases hp : NH.F.parent a with
        | none =>
          have hda : NH.F.depth a = 0 := NH.F.depth_root a hp; omega
        | some p =>
          have hne_z : z ≠ a := by
            intro h; subst h; omega
          have hzp := NH.F.isAncestor_of_parent_ne hp hza hne_z
          have hdp := NH.F.depth_parent a p hp
          exact ih p (by omega) (hclosed a ha hne p hp) hzp
    exact hgen (NH.F.depth u - NH.F.depth z) u rfl hu hzu
  have hnot_anc_w_iff : ∀ z u, NH.F.IsAncestor z u →
      (¬ NH.F.IsAncestor z w ↔ ¬ NH.F.IsAncestor z x ∨ ¬ NH.F.IsAncestor z y) := by
    intro z u hzu
    constructor
    · intro hnw
      by_contra hboth; push Not at hboth
      have hd_le := NH.F.lca_greatest_depth hw z hboth.1 hboth.2
      have hzw : NH.F.IsAncestor z w := by
        refine ⟨hd_le, ?_⟩
        rw [← hwx.2, NH.F.ancestorAt_ancestorAt hd_le hwx.1, hboth.1.2]
      exact hnw hzw
    · rintro (hnx | hny) hzw
      · exact hnx (NH.F.isAncestor_trans hzw hwx)
      · exact hny (NH.F.isAncestor_trans hzw hwy)
  have hSx_eq : Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z x ∧ ¬ NH.F.IsAncestor z w) =
      (T.erase r).filter (fun z : Fin D.N => NH.F.IsAncestor z x ∧ ¬ NH.F.IsAncestor z y) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hzx, hnw⟩
      have hny : ¬ NH.F.IsAncestor z y := by
        rcases (hnot_anc_w_iff z x hzx).mp hnw with h | h
        · exact absurd hzx h
        · exact h
      have hzr : z ≠ r := fun h => hny (h ▸ hroot y hy)
      have hrz : NH.F.IsAncestor r z := by
        have hrx := hroot x hx
        have hdr_le : NH.F.depth r ≤ NH.F.depth z := by
          by_contra hgt; push Not at hgt
          have hzr' : NH.F.IsAncestor z r := ⟨le_of_lt hgt, by
            rw [← hrx.2, NH.F.ancestorAt_ancestorAt (le_of_lt hgt) hrx.1, hzx.2]⟩
          exact hny (NH.F.isAncestor_trans hzr' (hroot y hy))
        exact ⟨hdr_le, by rw [← hzx.2, NH.F.ancestorAt_ancestorAt hdr_le hzx.1, hrx.2]⟩
      exact ⟨⟨hzr, hanc_in_T z x hx hzx hrz⟩, hzx, hny⟩
    · rintro ⟨_, hzx, hny⟩
      exact ⟨hzx, (hnot_anc_w_iff z x hzx).mpr (Or.inr hny)⟩
  have hSy_eq : Finset.univ.filter (fun z : Fin D.N => NH.F.IsAncestor z y ∧ ¬ NH.F.IsAncestor z w) =
      (T.erase r).filter (fun z : Fin D.N => NH.F.IsAncestor z y ∧ ¬ NH.F.IsAncestor z x) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hzy, hnw⟩
      have hnx : ¬ NH.F.IsAncestor z x := by
        rcases (hnot_anc_w_iff z y hzy).mp hnw with h | h
        · exact h
        · exact absurd hzy h
      have hzr : z ≠ r := fun h => hnx (h ▸ hroot x hx)
      have hrz : NH.F.IsAncestor r z := by
        have hry := hroot y hy
        have hdr_le : NH.F.depth r ≤ NH.F.depth z := by
          by_contra hgt; push Not at hgt
          have hzr' : NH.F.IsAncestor z r := ⟨le_of_lt hgt, by
            rw [← hry.2, NH.F.ancestorAt_ancestorAt (le_of_lt hgt) hry.1, hzy.2]⟩
          exact hnx (NH.F.isAncestor_trans hzr' (hroot x hx))
        exact ⟨hdr_le, by rw [← hzy.2, NH.F.ancestorAt_ancestorAt hdr_le hzy.1, hry.2]⟩
      exact ⟨⟨hzr, hanc_in_T z y hy hzy hrz⟩, hzy, hnx⟩
    · rintro ⟨_, hzy, hnx⟩
      exact ⟨hzy, (hnot_anc_w_iff z y hzy).mpr (Or.inl hnx)⟩
  unfold fDist; rw [hw]; dsimp only
  rw [fRootDistSpec_sub_eq NH hwx, fRootDistSpec_sub_eq NH hwy, hSx_eq, hSy_eq]
  rw [← Finset.sum_filter, ← Finset.sum_union]
  · congr 1; ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by simp [h2, h3]⟩
      · exact ⟨h1, by simp [h2, h3]⟩
    · rintro ⟨h1, hne⟩
      by_cases hzx : NH.F.IsAncestor z x
      · left; exact ⟨h1, hzx, fun hzy => by simp [hzx, hzy] at hne⟩
      · right; refine ⟨h1, ?_, hzx⟩
        by_contra hzy; simp [hzx, hzy] at hne
  · rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1

/-- On a cyclic sequence of length `k`, an interval predicate `a ≤ i ∧ i < b`
transitions between `true` and `false` at most twice! -/
private theorem cyclic_interval_transitions_le_two (k : ℕ) (hk : 0 < k) (a b : ℕ) :
    ((Finset.range k).filter fun i =>
      decide (a ≤ i ∧ i < b) ≠ decide (a ≤ (i + 1) % k ∧ (i + 1) % k < b)).card ≤ 2 := by
  set P : ℕ → Prop := fun i => a ≤ i ∧ i < b
  set S1 := (Finset.range k).filter fun i => ¬ P i ∧ P ((i + 1) % k)
  set S2 := (Finset.range k).filter fun i => P i ∧ ¬ P ((i + 1) % k)
  have hsub : ((Finset.range k).filter fun i =>
      decide (P i) ≠ decide (P ((i + 1) % k))) ⊆ S1 ∪ S2 := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    rw [Finset.mem_union]
    by_cases hp : P i
    · right; refine Finset.mem_filter.mpr ⟨hmem.1, hp, fun hp' => ?_⟩
      simp [hp, hp'] at hmem
    · left; refine Finset.mem_filter.mpr ⟨hmem.1, hp, ?_⟩
      by_contra hp'; simp [hp, hp'] at hmem
  have hcard1 : S1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hir : i < k := Finset.mem_range.mp hi'.1
    have hjr : j < k := Finset.mem_range.mp hj'.1
    have hnext : ∀ t < k, ¬ P t → P ((t + 1) % k) → (t + 1) % k = a ∨ (t + 1) % k = 0 := by
      intro t ht hnt hpnt
      by_cases hlast : t + 1 = k
      · right; rw [hlast, Nat.mod_self]
      · have hlt : t + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hlt] at hpnt ⊢
        left
        have : ¬ (a ≤ t ∧ t < b) := hnt
        have : a ≤ t + 1 ∧ t + 1 < b := hpnt
        omega
    have heq_mod : (i + 1) % k = (j + 1) % k := by
      rcases hnext i hir hi'.2.1 hi'.2.2 with h1 | h1 <;>
      rcases hnext j hjr hj'.2.1 hj'.2.2 with h2 | h2
      · rw [h1, h2]
      · have h0 : P 0 := h2 ▸ hj'.2.2
        have hlt_a : a = 0 := by have := h0.1; omega
        rw [hlt_a] at h1; rw [h1, h2]
      · have h0 : P 0 := h1 ▸ hi'.2.2
        have hlt_a : a = 0 := by have := h0.1; omega
        rw [hlt_a] at h2; rw [h1, h2]
      · rw [h1, h2]
    by_cases hi1 : i + 1 = k <;> by_cases hj1 : j + 1 = k
    · omega
    · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
    · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_mod; omega
  have hcard2 : S2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hir : i < k := Finset.mem_range.mp hi'.1
    have hjr : j < k := Finset.mem_range.mp hj'.1
    have hcase : ∀ t < k, P t → ¬ P ((t + 1) % k) → t + 1 = b ∨ t + 1 = k := by
      intro t ht hpt hnpnt
      by_cases hlast : t + 1 = k
      · exact Or.inr hlast
      · left
        have hlt : t + 1 < k := by omega
        rw [Nat.mod_eq_of_lt hlt] at hnpnt
        have : a ≤ t ∧ t < b := hpt
        have : ¬ (a ≤ t + 1 ∧ t + 1 < b) := hnpnt
        omega
    rcases hcase i hir hi'.2.1 hi'.2.2 with h1 | h1 <;>
    rcases hcase j hjr hj'.2.1 hj'.2.2 with h2 | h2
    · omega
    · have hkj : j < b := hj'.2.1.2
      omega
    · have hki : i < b := hi'.2.1.2
      omega
    · omega
  calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ 2 := by omega

/-- **Key Tour Lemma**: For any connected `F`-subtree `T` with root `r`, and any
`fPre`-sorted list `vs` of vertices in `T`, the closed cycle `F`-distance of `vs`
is at most `2 * ∑ z ∈ T.erase r, NH.fWeight z`. -/
private theorem fDist_sorted_cycle_le_two_sum {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D)
    (fPre : Fin D.N → ℕ)
    (hsub_int : ∀ z : Fin D.N, ∃ lo hi : ℕ, ∀ x : Fin D.N, NH.F.IsAncestor z x ↔ lo ≤ fPre x ∧ fPre x < hi)
    (T : Finset (Fin D.N)) (r : Fin D.N)
    (hroot : ∀ x ∈ T, NH.F.IsAncestor r x)
    (hclosed : ∀ x ∈ T, x ≠ r → ∀ p, NH.F.parent x = some p → p ∈ T)
    (vs : List (Fin D.N)) (hne : vs ≠ [])
    (hmem : ∀ x ∈ vs, x ∈ T)
    (hsort : vs.Pairwise (fun a b => fPre a ≤ fPre b)) :
    (∑ i : Fin vs.length,
      fDist NH (vs[i.val]'i.isLt)
        (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)))) ≤
    2 * ∑ z ∈ T.erase r, NH.fWeight z := by
  have hk : 0 < vs.length := List.length_pos_of_ne_nil hne
  let stepDist : Fin vs.length → ℝ := fun i =>
    fDist NH (vs[i.val]'i.isLt) (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hk))
  change (∑ i : Fin vs.length, stepDist i) ≤ _
  have hstep_ind : ∀ i : Fin vs.length,
      stepDist i = ∑ z ∈ T.erase r,
        if (decide (NH.F.IsAncestor z (vs[i.val]'i.isLt)) ≠
            decide (NH.F.IsAncestor z (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hk))))
        then NH.fWeight z else 0 := by
    intro i
    exact (fDist_eq_sum_indicator NH T r hroot hclosed
      (hmem _ (List.getElem_mem i.isLt))
      (hmem _ (List.getElem_mem (Nat.mod_lt _ hk)))).2
  simp_rw [hstep_ind]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  obtain ⟨lo, hi, hlo_hi⟩ := hsub_int z
  -- Because `vs` is sorted by `fPre`, `{i < k | lo ≤ fPre vs[i] < hi}` is a contiguous interval `[a, b)`!
  let hit : Finset ℕ := (Finset.range vs.length).filter fun i =>
    if h : i < vs.length then lo ≤ fPre (vs[i]'h) ∧ fPre (vs[i]'h) < hi else False
  have hex_ab : ∃ a b : ℕ, ∀ (i : ℕ) (hi' : i < vs.length),
      NH.F.IsAncestor z (vs[i]'hi') ↔ a ≤ i ∧ i < b := by
    by_cases hne_hit : hit.Nonempty
    · refine ⟨hit.min' hne_hit, hit.max' hne_hit + 1, fun i hi' => ?_⟩
      rw [hlo_hi]
      constructor
      · intro hsat
        have him : i ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', by simp [hi', hsat]⟩
        exact ⟨Finset.min'_le _ i him, Nat.lt_succ_of_le (Finset.le_max' _ i him)⟩
      · rintro ⟨hge, hlt⟩
        set a0 := hit.min' hne_hit
        set b0 := hit.max' hne_hit
        have ha0_m := Finset.mem_filter.mp (Finset.min'_mem hit hne_hit)
        have hb0_m := Finset.mem_filter.mp (Finset.max'_mem hit hne_hit)
        have ha0_lt : a0 < vs.length := Finset.mem_range.mp ha0_m.1
        have hb0_lt : b0 < vs.length := Finset.mem_range.mp hb0_m.1
        have ha0_s : lo ≤ fPre (vs[a0]'ha0_lt) ∧ fPre (vs[a0]'ha0_lt) < hi := by
          have h2 := ha0_m.2; dsimp only [hit] at h2; rw [dif_pos ha0_lt] at h2; exact h2
        have hb0_s : lo ≤ fPre (vs[b0]'hb0_lt) ∧ fPre (vs[b0]'hb0_lt) < hi := by
          have h2 := hb0_m.2; dsimp only [hit] at h2; rw [dif_pos hb0_lt] at h2; exact h2
        have hmono := List.pairwise_iff_getElem.mp hsort
        have h1 : fPre (vs[a0]'ha0_lt) ≤ fPre (vs[i]'hi') := by
          rcases lt_or_eq_of_le hge with h | h
          · exact hmono a0 i ha0_lt hi' h
          · subst h; exact le_refl _
        have h2 : fPre (vs[i]'hi') ≤ fPre (vs[b0]'hb0_lt) := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
          · exact hmono i b0 hi' hb0_lt h
          · subst h; exact le_refl _
        exact ⟨le_trans ha0_s.1 h1, lt_of_le_of_lt h2 hb0_s.2⟩
    · refine ⟨0, 0, fun i hi' => ?_⟩
      rw [hlo_hi]
      constructor
      · intro hsat
        exfalso; exact hne_hit ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', by simp [hi', hsat]⟩⟩
      · intro h; omega
  obtain ⟨a, b, hab⟩ := hex_ab
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (Finset.univ.filter fun i : Fin vs.length =>
      decide (NH.F.IsAncestor z (vs[i.val]'i.isLt)) ≠
      decide (NH.F.IsAncestor z (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hk)))).card ≤ 2 := by
    have heq_card : (Finset.univ.filter fun i : Fin vs.length =>
        decide (NH.F.IsAncestor z (vs[i.val]'i.isLt)) ≠
        decide (NH.F.IsAncestor z (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hk)))).card =
        ((Finset.range vs.length).filter fun i =>
          decide (a ≤ i ∧ i < b) ≠ decide (a ≤ (i + 1) % vs.length ∧ (i + 1) % vs.length < b)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        have h := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩
        simpa [hab i.val i.isLt, hab ((i.val + 1) % vs.length) (Nat.mod_lt _ hk)] using h
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro j hj
        have h := Finset.mem_filter.mp hj
        have hlt : j < vs.length := Finset.mem_range.mp h.1
        refine ⟨⟨j, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [hab j hlt, hab ((j + 1) % vs.length) (Nat.mod_lt _ hk)] using h.2
    rw [heq_card]
    exact cyclic_interval_transitions_le_two vs.length hk a b
  have hcast : ((Finset.univ.filter fun i : Fin vs.length =>
      decide (NH.F.IsAncestor z (vs[i.val]'i.isLt)) ≠
      decide (NH.F.IsAncestor z (vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ hk)))).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard_le
  exact mul_le_mul_of_nonneg_right hcast (NH.fWeight_nonneg z)

/-- Closed-cycle `F`-distance is invariant under cyclic rotation `l2 ++ l1` vs `l1 ++ l2`,
so any cyclic rotation of an `fPre`-sorted list in `T` has closed cycle length `≤ 2 * ∑_{T \ {r}} fWeight`. -/
private theorem fDist_cyclic_path_le_two_sum {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D)
    (fPre : Fin D.N → ℕ)
    (hsub_int : ∀ z : Fin D.N, ∃ lo hi : ℕ, ∀ x : Fin D.N, NH.F.IsAncestor z x ↔ lo ≤ fPre x ∧ fPre x < hi)
    (T : Finset (Fin D.N)) (r : Fin D.N)
    (hroot : ∀ x ∈ T, NH.F.IsAncestor r x)
    (hclosed : ∀ x ∈ T, x ≠ r → ∀ p, NH.F.parent x = some p → p ∈ T)
    (l1 l2 : List (Fin D.N)) (hne : l2 ++ l1 ≠ [])
    (hmem : ∀ x ∈ l2 ++ l1, x ∈ T)
    (hsort : (l1 ++ l2).Pairwise (fun a b => fPre a ≤ fPre b)) :
    (∑ i : Fin (l2 ++ l1).length,
      fDist NH ((l2 ++ l1)[i.val]'i.isLt)
        ((l2 ++ l1)[(i.val + 1) % (l2 ++ l1).length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)))) ≤
    2 * ∑ z ∈ T.erase r, NH.fWeight z := by
  have hlen_eq : (l2 ++ l1).length = (l1 ++ l2).length := by simp [add_comm]
  have hne' : l1 ++ l2 ≠ [] := by
    intro h; apply hne; rw [← List.length_eq_zero_iff, hlen_eq, h]; rfl
  have hk : 0 < (l1 ++ l2).length := List.length_pos_of_ne_nil hne'
  have hk' : 0 < (l2 ++ l1).length := List.length_pos_of_ne_nil hne
  have hrot_get : ∀ (j : ℕ) (hj : j < (l2 ++ l1).length),
      (l2 ++ l1)[j]'hj = (l1 ++ l2)[(j + l1.length) % (l1 ++ l2).length]'(Nat.mod_lt _ hk) := by
    intro j hj
    by_cases h : j < l2.length
    · rw [List.getElem_append_left h]
      have hmod : (j + l1.length) % (l1 ++ l2).length = l1.length + j := by
        rw [Nat.mod_eq_of_lt (by simp; omega)]; omega
      have hget : (l1 ++ l2)[(j + l1.length) % (l1 ++ l2).length]'(Nat.mod_lt _ hk) =
          (l1 ++ l2)[l1.length + j]'(by simp; omega) := by congr 1
      rw [hget, List.getElem_append_right (by omega)]
      congr 1; omega
    · rw [List.getElem_append_right (by omega)]
      have hlen_j : j < l2.length + l1.length := by simpa using hj
      have hmod : (j + l1.length) % (l1 ++ l2).length = j - l2.length := by
        have h1 : j + l1.length = (j - l2.length) + (l1 ++ l2).length := by simp; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by simp; omega)]
      have hget : (l1 ++ l2)[(j + l1.length) % (l1 ++ l2).length]'(Nat.mod_lt _ hk) =
          (l1 ++ l2)[j - l2.length]'(by simp; omega) := by congr 1
      rw [hget, List.getElem_append_left (by omega)]
  have hsum_eq :
      (∑ i : Fin (l2 ++ l1).length,
        fDist NH ((l2 ++ l1)[i.val]'i.isLt)
          ((l2 ++ l1)[(i.val + 1) % (l2 ++ l1).length]'(Nat.mod_lt _ hk'))) =
      (∑ i : Fin (l1 ++ l2).length,
        fDist NH ((l1 ++ l2)[i.val]'i.isLt)
          ((l1 ++ l2)[(i.val + 1) % (l1 ++ l2).length]'(Nat.mod_lt _ hk))) := by
    refine Finset.sum_bij (fun i _ => ⟨(i.val + l1.length) % (l1 ++ l2).length, Nat.mod_lt _ hk⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ heq
      have heq_v : (i1.val + l1.length) % (l1 ++ l2).length = (i2.val + l1.length) % (l1 ++ l2).length :=
        congrArg Fin.val heq
      have h1 : i1.val < (l1 ++ l2).length := by rw [← hlen_eq]; exact i1.isLt
      have h2 : i2.val < (l1 ++ l2).length := by rw [← hlen_eq]; exact i2.isLt
      have hdiff1 : ((i1.val + l1.length) + ((l1 ++ l2).length - l1.length)) % (l1 ++ l2).length = i1.val := by
        have : i1.val + l1.length + ((l1 ++ l2).length - l1.length) = i1.val + (l1 ++ l2).length := by
          simp; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      have hdiff2 : ((i2.val + l1.length) + ((l1 ++ l2).length - l1.length)) % (l1 ++ l2).length = i2.val := by
        have : i2.val + l1.length + ((l1 ++ l2).length - l1.length) = i2.val + (l1 ++ l2).length := by
          simp; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      exact Fin.ext (by rw [← hdiff1, ← hdiff2, Nat.add_mod, heq_v, ← Nat.add_mod])
    · intro j _
      let iv := (j.val + (l1 ++ l2).length - l1.length) % (l1 ++ l2).length
      refine ⟨⟨iv, by rw [hlen_eq]; exact Nat.mod_lt _ hk⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp only [iv]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hle : l1.length ≤ (l1 ++ l2).length := by simp
      have hadd : j.val + (l1 ++ l2).length - l1.length + l1.length = j.val + (l1 ++ l2).length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · intro i _
      have hnext_lt : (i.val + 1) % (l2 ++ l1).length < (l2 ++ l1).length := Nat.mod_lt _ hk'
      rw [hrot_get i.val i.isLt, hrot_get _ hnext_lt]
      congr 1
      have hmod : ((i.val + 1) % (l2 ++ l1).length + l1.length) % (l1 ++ l2).length =
          ((i.val + l1.length) % (l1 ++ l2).length + 1) % (l1 ++ l2).length := by
        have hm1 : (i.val + 1) % (l2 ++ l1).length = (i.val + 1) % (l1 ++ l2).length :=
          congrArg ((i.val + 1) % ·) hlen_eq
        rw [hm1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      congr 1
  rw [hsum_eq]
  exact fDist_sorted_cycle_le_two_sum NH fPre hsub_int T r hroot hclosed (l1 ++ l2) hne'
    (fun x hx => hmem x (by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append.mpr (Or.inr h)
      · exact List.mem_append.mpr (Or.inl h)))
    hsort

/-- Helper: sum of `fDist` along a closed tour `x₀ → y₁ → ... → y_m → x₀` equals
the cyclic sum of `x₀ :: ys` when `ys` is nonempty (and `0` when `ys = []`). -/
private noncomputable def closedWalkFDist {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (start : Fin D.N) : Fin D.N → List (Fin D.N) → ℝ
  | cur, [] => fDist NH cur start
  | cur, y :: rest => fDist NH cur y + closedWalkFDist NH start y rest

private theorem closedWalkFDist_eq_cycle_sum {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (x0 : Fin D.N) (ys : List (Fin D.N)) :
    closedWalkFDist NH x0 x0 ys =
      ∑ i : Fin (x0 :: ys).length,
        fDist NH ((x0 :: ys)[i.val]'i.isLt)
          ((x0 :: ys)[(i.val + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp))) := by
  have hgen : ∀ (ys : List (Fin D.N)) (cur : Fin D.N),
      closedWalkFDist NH x0 cur ys =
        fDist NH cur ((ys ++ [x0])[0]'(by simp)) +
        ∑ i : Fin ys.length,
          fDist NH ((ys ++ [x0])[i.val]'(by simp)) ((ys ++ [x0])[i.val + 1]'(by simp)) := by
    intro ys
    induction ys with
    | nil => intro cur; simp [closedWalkFDist]
    | cons y rest ih =>
      intro cur
      simp only [closedWalkFDist, List.cons_append, List.getElem_cons_zero, List.length_cons]
      rw [ih y, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [hgen ys x0]
  have hlen_c : (x0 :: ys).length = ys.length + 1 := rfl
  have hrhs_succ : (∑ i : Fin (x0 :: ys).length,
      fDist NH ((x0 :: ys)[i.val]'i.isLt)
        ((x0 :: ys)[(i.val + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp)))) =
      fDist NH ((x0 :: ys)[0]'(by simp))
        ((x0 :: ys)[(0 + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp))) +
      ∑ i : Fin ys.length,
        fDist NH ((x0 :: ys)[i.val + 1]'(by simp))
          ((x0 :: ys)[(i.val + 1 + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp))) :=
    Fin.sum_univ_succ (n := ys.length) (fun i : Fin (ys.length + 1) =>
      fDist NH ((x0 :: ys)[i.val]'i.isLt)
        ((x0 :: ys)[(i.val + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp))))
  rw [hrhs_succ]
  have hhead : fDist NH x0 ((ys ++ [x0])[0]'(by simp)) =
      fDist NH ((x0 :: ys)[0]'(by simp))
        ((x0 :: ys)[(0 + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp))) := by
    cases ys with
    | nil => simp
    | cons y rest =>
      simp only [List.cons_append, List.getElem_cons_zero]
      congr 1
  rw [hhead]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hilt : i.val < ys.length := i.isLt
  have h1 : (ys ++ [x0])[i.val]'(by simp) = (x0 :: ys)[i.val + 1]'(by simp) := by
    rw [List.getElem_append_left hilt, List.getElem_cons_succ]
  have h2 : (ys ++ [x0])[i.val + 1]'(by simp) =
      (x0 :: ys)[(i.val + 1 + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp)) := by
    by_cases hlast : i.val + 1 < ys.length
    · rw [List.getElem_append_left hlast]
      have hmod : (i.val + 1 + 1) % (x0 :: ys).length = i.val + 2 := Nat.mod_eq_of_lt (by simp; omega)
      have hget : (x0 :: ys)[(i.val + 1 + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp)) =
          (x0 :: ys)[i.val + 2]'(by simp; omega) := by congr 1
      rw [hget]; rfl
    · have heq : i.val + 1 = ys.length := by omega
      have hget1 : (ys ++ [x0])[i.val + 1]'(by simp) = x0 := by
        rw [List.getElem_append_right (by omega)]; simp [heq]
      have hmod : (i.val + 1 + 1) % (x0 :: ys).length = 0 := by
        simp only [List.length_cons, heq, Nat.mod_self]
      have hget2 : (x0 :: ys)[(i.val + 1 + 1) % (x0 :: ys).length]'(Nat.mod_lt _ (by simp)) =
          (x0 :: ys)[0]'(by simp) := by congr 1
      rw [hget1, hget2]; rfl
  rw [h1, h2]

/-! ## Section 3: Light Arc Classification, Provisional Reps, and Cyclic Adjacency Setup -/

/-- A classified light interchild arc `e` at its hierarchy LCA `X` from child `c1` to `c2`. -/
private structure LightArcRec (K M : ℕ) where
  X : Fin K
  c1 : Fin K
  c2 : Fin K
  e : Fin M

/-- Classify all light arcs `e` (`D.len e < NH.nu X` at `X = lca(leaf (src e), leaf (dst e))`)
in `O(M)` ops using `TreeQueryIndex`. -/
private noncomputable def classifyLightArcs {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hIdx : TreeQueryIndex NH.forest) :
    Comp (List (LightArcRec NH.K D.M)) :=
  Comp.foldlM
    (fun (acc : List (LightArcRec NH.K D.M)) (e : Fin D.M) =>
      Comp.bind (hIdx.queryLCA (NH.leaf (D.src e)) (NH.leaf (D.dst e))) fun ow =>
        match ow with
        | none => Comp.pure acc
        | some X =>
          Comp.bind (Comp.emit .arrayRead (NH.isInternal X)) fun isInt =>
            if hI : isInt = true then
              Comp.bind (Comp.realLt (D.len e) (NH.nu X)) fun isLt =>
                if isLt then
                  if h1 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.src e)) then
                    if h2 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.dst e)) then
                      Comp.bind (hIdx.queryLA (NH.leaf (D.src e)) (NH.forest.depth X + 1) h1) fun c1 =>
                      Comp.bind (hIdx.queryLA (NH.leaf (D.dst e)) (NH.forest.depth X + 1) h2) fun c2 =>
                        Comp.emit .arrayWrite (⟨X, c1, c2, e⟩ :: acc)
                    else Comp.pure acc
                  else Comp.pure acc
                else Comp.pure acc
            else Comp.pure acc)
    []
    (List.finRange D.M)

private theorem classifyLightArcs_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hIdx : TreeQueryIndex NH.forest) :
    let ls := (classifyLightArcs NH hIdx).val
    ls.length ≤ D.M ∧
    (ls.map (·.e)).Nodup ∧
    (∀ a ∈ ls,
      NH.isInternal a.X = true ∧
      NH.forest.parent a.c1 = some a.X ∧
      NH.forest.parent a.c2 = some a.X ∧
      a.c1 ≠ a.c2 ∧
      NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
      NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧
      D.len a.e < NH.nu a.X) ∧
    (∀ (X c1 c2 : Fin NH.K) (e : Fin D.M),
      NH.isInternal X = true →
      NH.forest.parent c1 = some X → NH.forest.parent c2 = some X → c1 ≠ c2 →
      NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
      NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) →
      D.len e < NH.nu X →
      ∃ a ∈ ls, a.X = X ∧ a.c1 = c1 ∧ a.c2 = c2 ∧ a.e = e) ∧
    (classifyLightArcs NH hIdx).cost ≤ (55 * treeQueryOverhead + 5) * D.M + 1 := by
  have hκpos := treeQueryOverhead_pos
  let step : List (LightArcRec NH.K D.M) → Fin D.M → Comp (List (LightArcRec NH.K D.M)) :=
    fun acc e =>
      Comp.bind (hIdx.queryLCA (NH.leaf (D.src e)) (NH.leaf (D.dst e))) fun ow =>
        match ow with
        | none => Comp.pure acc
        | some X =>
          Comp.bind (Comp.emit .arrayRead (NH.isInternal X)) fun isInt =>
            if hI : isInt = true then
              Comp.bind (Comp.realLt (D.len e) (NH.nu X)) fun isLt =>
                if isLt then
                  if h1 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.src e)) then
                    if h2 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.dst e)) then
                      Comp.bind (hIdx.queryLA (NH.leaf (D.src e)) (NH.forest.depth X + 1) h1) fun c1 =>
                      Comp.bind (hIdx.queryLA (NH.leaf (D.dst e)) (NH.forest.depth X + 1) h2) fun c2 =>
                        Comp.emit .arrayWrite (⟨X, c1, c2, e⟩ :: acc)
                    else Comp.pure acc
                  else Comp.pure acc
                else Comp.pure acc
            else Comp.pure acc
  have hstep_cost : ∀ acc e, (step acc e).cost ≤ 55 * treeQueryOverhead := by
    intro acc e
    dsimp only [step]
    simp only [Comp.bind_cost', Comp.pure_cost]
    have hq := hIdx.queryLCA_cost_le (NH.leaf (D.src e)) (NH.leaf (D.dst e))
    cases (hIdx.queryLCA (NH.leaf (D.src e)) (NH.leaf (D.dst e))).val with
    | none => simp; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    | some X =>
      simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      cases hI : NH.isInternal X with
      | false => simp only [Bool.false_eq_true, ↓reduceDIte, Comp.pure_cost]; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
      | true =>
        simp only [↓reduceDIte, Comp.bind_cost', Comp.realLt_cost]
        cases hlt : (Comp.realLt (D.len e) (NH.nu X)).val with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Comp.pure_cost]; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
        | true =>
          simp only [↓reduceIte]
          by_cases h1 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.src e))
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.dst e))
            · simp only [h2, ↓reduceDIte, Comp.bind_cost', Comp.emit_cost]
              have q1 := hIdx.queryLA_cost_le (NH.leaf (D.src e)) (NH.forest.depth X + 1) h1
              have q2 := hIdx.queryLA_cost_le (NH.leaf (D.dst e)) (NH.forest.depth X + 1) h2
              first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
            · simp only [h2, ↓reduceDIte, Comp.pure_cost]; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
          · simp only [h1, ↓reduceDIte, Comp.pure_cost]; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
  have hstep_spec : ∀ acc e,
      ((step acc e).val = acc ∧
        ∀ X c1 c2, NH.isInternal X = true → NH.forest.parent c1 = some X →
          NH.forest.parent c2 = some X → c1 ≠ c2 →
          NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
          NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) →
          ¬ (D.len e < NH.nu X)) ∨
      (∃ a : LightArcRec NH.K D.M, (step acc e).val = a :: acc ∧ a.e = e ∧
        NH.isInternal a.X = true ∧ NH.forest.parent a.c1 = some a.X ∧
        NH.forest.parent a.c2 = some a.X ∧ a.c1 ≠ a.c2 ∧
        NH.forest.IsAncestor a.c1 (NH.leaf (D.src e)) ∧
        NH.forest.IsAncestor a.c2 (NH.leaf (D.dst e)) ∧ D.len e < NH.nu a.X ∧
        (∀ X c1 c2, NH.forest.parent c1 = some X → NH.forest.parent c2 = some X → c1 ≠ c2 →
          NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
          NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) →
          a.X = X ∧ a.c1 = c1 ∧ a.c2 = c2)) := by
    intro acc e
    have hlca_unique : ∀ X c1 c2, NH.forest.parent c1 = some X → NH.forest.parent c2 = some X →
        c1 ≠ c2 → NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
        NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) →
        NH.forest.lca (NH.leaf (D.src e)) (NH.leaf (D.dst e)) = some X := by
      intro X c1 c2 hp1 hp2 hne ha1 ha2
      have hX1 := NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hp1) ha1
      have hX2 := NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hp2) ha2
      have hsame := (NH.forest.sameComponent_iff_exists_common _ _).mpr ⟨X, hX1, hX2⟩
      have hl_ne : NH.forest.lca (NH.leaf (D.src e)) (NH.leaf (D.dst e)) ≠ none :=
        fun h => ((NH.forest.lca_eq_none_iff _ _).mp h) hsame
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hl_ne
      have ⟨hw1, hw2⟩ := NH.forest.lca_is_common_ancestor hw
      have hle := NH.forest.lca_greatest_depth hw X hX1 hX2
      have hd_eq : NH.forest.depth w = NH.forest.depth X := by
        by_contra hne_d
        have hgt : NH.forest.depth X + 1 ≤ NH.forest.depth w := by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
        have hd1 := NH.forest.depth_parent c1 X hp1
        have hd2 := NH.forest.depth_parent c2 X hp2
        have ha_c1 : NH.forest.IsAncestor c1 w := ⟨by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]), by
          rw [← hw1.2, NH.forest.ancestorAt_ancestorAt (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hw1.1, ha1.2]⟩
        have ha_c2 : NH.forest.IsAncestor c2 w := ⟨by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]), by
          rw [← hw2.2, NH.forest.ancestorAt_ancestorAt (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hw2.1, ha2.2]⟩
        exact hne (NH.forest.isAncestor_of_eq_depth ha_c1 ha_c2 (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])))
      have hwx : w = X := NH.forest.isAncestor_of_eq_depth hw1 hX1 hd_eq
      rw [hw, hwx]
    dsimp only [step]
    simp only [Comp.bind_val', hIdx.queryLCA_val]
    cases hl : NH.forest.lca (NH.leaf (D.src e)) (NH.leaf (D.dst e)) with
    | none =>
      left; refine ⟨rfl, fun X c1 c2 _ hp1 hp2 hne ha1 ha2 _ => ?_⟩
      have := hlca_unique X c1 c2 hp1 hp2 hne ha1 ha2; rw [hl] at this; cases this
    | some X =>
      simp only [Comp.bind_val', Comp.emit_val]
      by_cases hI : NH.isInternal X = true
      · simp only [hI, ↓reduceDIte, Comp.bind_val']
        have hlt_iff : (Comp.realLt (D.len e) (NH.nu X)).val = true ↔ D.len e < NH.nu X := by
          simp [Comp.realLt]
        by_cases hlt : D.len e < NH.nu X
        · have hltb : (Comp.realLt (D.len e) (NH.nu X)).val = true := hlt_iff.mpr hlt
          simp only [hltb, ↓reduceIte]
          have ⟨hX1, hX2⟩ := NH.forest.lca_is_common_ancestor hl
          have hne1 : X ≠ NH.leaf (D.src e) := fun h => by
            rw [h, NH.leaf_not_internal] at hI; exact Bool.noConfusion hI
          have hne2 : X ≠ NH.leaf (D.dst e) := fun h => by
            rw [h, NH.leaf_not_internal] at hI; exact Bool.noConfusion hI
          have h1 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.src e)) := by
            rcases lt_or_eq_of_le hX1.1 with h | h
            · first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
            · exfalso; apply hne1; have := hX1.2; rw [h, NH.forest.ancestorAt_depth] at this; exact this.symm
          have h2 : NH.forest.depth X + 1 ≤ NH.forest.depth (NH.leaf (D.dst e)) := by
            rcases lt_or_eq_of_le hX2.1 with h | h
            · first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
            · exfalso; apply hne2; have := hX2.2; rw [h, NH.forest.ancestorAt_depth] at this; exact this.symm
          simp only [h1, h2, ↓reduceDIte, Comp.bind_val', hIdx.queryLA_val, Comp.emit_val]
          set c1 := NH.forest.ancestorAt (NH.leaf (D.src e)) (NH.forest.depth X + 1)
          set c2 := NH.forest.ancestorAt (NH.leaf (D.dst e)) (NH.forest.depth X + 1)
          have ha1 : NH.forest.IsAncestor c1 (NH.leaf (D.src e)) := NH.forest.isAncestor_ancestorAt h1
          have ha2 : NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) := NH.forest.isAncestor_ancestorAt h2
          have hd1 : NH.forest.depth c1 = NH.forest.depth X + 1 := NH.forest.depth_ancestorAt h1
          have hd2 : NH.forest.depth c2 = NH.forest.depth X + 1 := NH.forest.depth_ancestorAt h2
          have hp1 : NH.forest.parent c1 = some X := by
            cases hp : NH.forest.parent c1 with
            | none => have := NH.forest.depth_root c1 hp; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
            | some p =>
              have hdp := NH.forest.depth_parent c1 p hp
              have hpeq := NH.forest.isAncestor_of_eq_depth
                (NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hp) ha1) hX1 (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
              rw [hpeq]
          have hp2 : NH.forest.parent c2 = some X := by
            cases hp : NH.forest.parent c2 with
            | none => have := NH.forest.depth_root c2 hp; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
            | some p =>
              have hdp := NH.forest.depth_parent c2 p hp
              have hpeq := NH.forest.isAncestor_of_eq_depth
                (NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hp) ha2) hX2 (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
              rw [hpeq]
          have hcne : c1 ≠ c2 := by
            intro heq
            have hle := NH.forest.lca_greatest_depth hl c1 ha1 (heq ▸ ha2)
            first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
          right
          refine ⟨⟨X, c1, c2, e⟩, rfl, rfl, hI, hp1, hp2, hcne, ha1, ha2, hlt, ?_⟩
          intro X' c1' c2' hp1' hp2' hne' ha1' ha2'
          have hXeq : X = X' := by
            have := hlca_unique X' c1' c2' hp1' hp2' hne' ha1' ha2'
            rw [hl] at this; exact Option.some.inj this
          subst hXeq
          have hd1' := NH.forest.depth_parent c1' X hp1'
          have hd2' := NH.forest.depth_parent c2' X hp2'
          exact ⟨rfl,
            NH.forest.isAncestor_of_eq_depth ha1 ha1' (hd1.trans hd1'.symm),
            NH.forest.isAncestor_of_eq_depth ha2 ha2' (hd2.trans hd2'.symm)⟩
        · have hltb : (Comp.realLt (D.len e) (NH.nu X)).val = false :=
            Bool.eq_false_iff.mpr (fun ht => hlt (hlt_iff.mp ht))
          left; refine ⟨by simp [hltb], fun X' c1 c2 _ hp1 hp2 hne ha1 ha2 => ?_⟩
          have hXeq : X = X' := by
            have := hlca_unique X' c1 c2 hp1 hp2 hne ha1 ha2
            rw [hl] at this; exact Option.some.inj this
          rwa [← hXeq]
      · left; refine ⟨by simp [hI], fun X' c1 c2 hI' hp1 hp2 hne ha1 ha2 => ?_⟩
        have hXeq : X = X' := by
          have := hlca_unique X' c1 c2 hp1 hp2 hne ha1 ha2
          rw [hl] at this; exact Option.some.inj this
        subst hXeq; exact absurd hI' hI
  have hfold : ∀ (es : List (Fin D.M)) (acc : List (LightArcRec NH.K D.M)),
      es.Nodup → (acc.map (·.e)).Nodup → (∀ a ∈ acc, a.e ∉ es) →
      (∀ a ∈ acc, NH.isInternal a.X = true ∧ NH.forest.parent a.c1 = some a.X ∧
        NH.forest.parent a.c2 = some a.X ∧ a.c1 ≠ a.c2 ∧
        NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
        NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu a.X) →
      let res := (Comp.foldlM step acc es).val
      res.length ≤ acc.length + es.length ∧
      (res.map (·.e)).Nodup ∧
      (∀ a ∈ res, NH.isInternal a.X = true ∧ NH.forest.parent a.c1 = some a.X ∧
        NH.forest.parent a.c2 = some a.X ∧ a.c1 ≠ a.c2 ∧
        NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
        NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu a.X) ∧
      (∀ a ∈ acc, a ∈ res) ∧
      (∀ (X c1 c2 : Fin NH.K) (e : Fin D.M), e ∈ es →
        NH.isInternal X = true → NH.forest.parent c1 = some X → NH.forest.parent c2 = some X →
        c1 ≠ c2 → NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
        NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) → D.len e < NH.nu X →
        ∃ a ∈ res, a.X = X ∧ a.c1 = c1 ∧ a.c2 = c2 ∧ a.e = e) := by
    intro es
    induction es with
    | nil =>
      intro acc _ hnd _ hgood
      rw [Fold.nil_val]
      exact ⟨by simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost], hnd, hgood, fun _ h => h, fun _ _ _ _ h => by cases h⟩
    | cons e rest ih =>
      intro acc hnd_es hnd_acc hdisj hgood
      obtain ⟨he_not, hrest_nd⟩ := List.nodup_cons.mp hnd_es
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', List.length_cons]
      rcases hstep_spec acc e with ⟨heq, hnone⟩ | ⟨a0, heq, hae, hI, hp1, hp2, hne, ha1, ha2, hlt, huniq⟩
      · rw [heq]
        have hrec := ih acc hrest_nd hnd_acc
          (fun a ha hmem => hdisj a ha (List.mem_cons_of_mem _ hmem)) hgood
        refine ⟨by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]), hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        intro X c1 c2 e' he' hI' hp1' hp2' hne' ha1' ha2' hlt'
        rcases List.mem_cons.mp he' with rfl | hr
        · exact absurd hlt' (hnone X c1 c2 hI' hp1' hp2' hne' ha1' ha2')
        · exact hrec.2.2.2.2 X c1 c2 e' hr hI' hp1' hp2' hne' ha1' ha2' hlt'
      · rw [heq]
        have hnd1 : ((a0 :: acc).map (·.e)).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd_acc⟩
          intro hm; obtain ⟨a, ha, hae'⟩ := List.mem_map.mp hm
          exact hdisj a ha (by rw [hae', hae]; exact List.mem_cons_self ..)
        have hdisj1 : ∀ a ∈ a0 :: acc, a.e ∉ rest := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hacc
          · rw [hae]; exact he_not
          · exact fun hr => hdisj a hacc (List.mem_cons_of_mem _ hr)
        have hgood1 : ∀ a ∈ a0 :: acc, NH.isInternal a.X = true ∧ NH.forest.parent a.c1 = some a.X ∧
            NH.forest.parent a.c2 = some a.X ∧ a.c1 ≠ a.c2 ∧
            NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
            NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu a.X := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hacc
          · rw [hae]; exact ⟨hI, hp1, hp2, hne, ha1, ha2, hlt⟩
          · exact hgood a hacc
        have hrec := ih (a0 :: acc) hrest_nd hnd1 hdisj1 hgood1
        refine ⟨by have := hrec.1; simp at this; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]), hrec.2.1, hrec.2.2.1,
          fun a ha => hrec.2.2.2.1 a (List.mem_cons_of_mem _ ha), ?_⟩
        intro X c1 c2 e' he' hI' hp1' hp2' hne' ha1' ha2' hlt'
        rcases List.mem_cons.mp he' with rfl | hr
        · obtain ⟨hX, hc1, hc2⟩ := huniq X c1 c2 hp1' hp2' hne' ha1' ha2'
          exact ⟨a0, hrec.2.2.2.1 a0 (List.mem_cons_self ..), hX, hc1, hc2, hae⟩
        · exact hrec.2.2.2.2 X c1 c2 e' hr hI' hp1' hp2' hne' ha1' ha2' hlt'
  have hall := hfold (List.finRange D.M) [] (List.nodup_finRange D.M) List.nodup_nil
    (fun _ h => by cases h) (fun _ h => by cases h)
  have hcost : (classifyLightArcs NH hIdx).cost ≤ (55 * treeQueryOverhead + 5) * D.M + 1 := by
    have h := Comp.foldlM_cost_le step (55 * treeQueryOverhead) hstep_cost [] (List.finRange D.M)
    rw [List.length_finRange] at h; exact h
  refine ⟨by have := hall.1; simp only [List.length_nil, List.length_finRange, zero_add] at this; exact this,
    hall.2.1, hall.2.2.1, ?_, hcost⟩
  intro X c1 c2 e hI hp1 hp2 hne ha1 ha2 hlt
  exact hall.2.2.2.2 X c1 c2 e (List.mem_finRange e) hI hp1 hp2 hne ha1 ha2 hlt

/-- Compute a provisional representative `provRep u : Fin D.N` below every `u : Fin NH.K`
(with `provRep (leaf x) = x`) in one bottom-up pass (`O(K + N)` ops). -/
private def computeProvRep {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hN : 0 < D.N)
    (hCh : Fin NH.K → List (Fin NH.K)) (revHOrder : List (Fin NH.K)) :
    Comp (Fin NH.K → Fin D.N) :=
  Comp.bind
    (Comp.foldlM
      (fun (m : Fin NH.K → Fin D.N) (x : Fin D.N) =>
        Comp.emit .arrayWrite (Function.update m (NH.leaf x) x))
      (fun _ => ⟨0, hN⟩)
      (List.finRange D.N))
    fun m0 =>
    Comp.foldlM
      (fun (m : Fin NH.K → Fin D.N) (u : Fin NH.K) =>
        match hCh u with
        | [] => Comp.emit .arrayRead m
        | c :: _ => Comp.emitN .arrayWrite 2 (Function.update m u (m c)))
      m0
      revHOrder

private theorem computeProvRep_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hN : 0 < D.N)
    (hCh : Fin NH.K → List (Fin NH.K))
    (hCh_mem : ∀ p c, c ∈ hCh p ↔ NH.forest.parent c = some p)
    (hOrder : List (Fin NH.K))
    (hperm : hOrder.Perm (List.finRange NH.K))
    (hpar : ∀ u p, NH.forest.parent u = some p → hOrder.idxOf p < hOrder.idxOf u) :
    let pr := (computeProvRep NH hN hCh hOrder.reverse).val
    (∀ u : Fin NH.K, NH.forest.IsAncestor u (NH.leaf (pr u))) ∧
    (∀ x : Fin D.N, pr (NH.leaf x) = x) ∧
    (computeProvRep NH hN hCh hOrder.reverse).cost ≤ 6 * D.N + 7 * NH.K + 2 := by
  have hleaf_init : ∀ (xs : List (Fin D.N)) (m : Fin NH.K → Fin D.N),
      xs.Nodup →
      (∀ x ∈ xs, (Comp.foldlM (fun f y => Comp.emit .arrayWrite (Function.update f (NH.leaf y) y)) m xs).val (NH.leaf x) = x) ∧
      (∀ u, (∀ x ∈ xs, u ≠ NH.leaf x) → (Comp.foldlM (fun f y => Comp.emit .arrayWrite (Function.update f (NH.leaf y) y)) m xs).val u = m u) := by
    intro xs
    induction xs with
    | nil => intro m _; rw [Fold.nil_val]; exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    | cons x rest ih =>
      intro m hnd
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hrec := ih (Function.update m (NH.leaf x) x) hrest_nd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.emit_val]
      refine ⟨fun y hy => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hr
        · rw [hrec.2 (NH.leaf y) (fun z hz heq => hx_not (NH.leaf_inj heq ▸ hz)), Function.update_self]
        · exact hrec.1 y hr
      · rw [hrec.2 u (fun z hz => hu z (List.mem_cons_of_mem _ hz)),
          Function.update_of_ne (hu x (List.mem_cons_self ..))]
  set m0 := (Comp.foldlM
    (fun (m : Fin NH.K → Fin D.N) (x : Fin D.N) =>
      Comp.emit .arrayWrite (Function.update m (NH.leaf x) x))
    (fun _ => ⟨0, hN⟩) (List.finRange D.N)).val
  have hm0_leaf : ∀ x : Fin D.N, m0 (NH.leaf x) = x :=
    fun x => (hleaf_init (List.finRange D.N) _ (List.nodup_finRange D.N)).1 x (List.mem_finRange x)
  have hnd_rev : hOrder.reverse.Nodup := List.nodup_reverse.mpr (hperm.nodup_iff.mpr (List.nodup_finRange NH.K))
  have hrev_par : ∀ u p, NH.forest.parent u = some p → hOrder.reverse.idxOf u < hOrder.reverse.idxOf p := by
    intro u p hp
    have hlt := hpar u p hp
    have hnd := hperm.nodup_iff.mpr (List.nodup_finRange NH.K)
    have hu_m : u ∈ hOrder := hperm.mem_iff.mpr (List.mem_finRange u)
    have hp_m : p ∈ hOrder := hperm.mem_iff.mpr (List.mem_finRange p)
    have hlen : hOrder.reverse.length = hOrder.length := List.length_reverse
    have hiu : hOrder.idxOf u < hOrder.length := List.idxOf_lt_length_iff.mpr hu_m
    have hip : hOrder.idxOf p < hOrder.length := List.idxOf_lt_length_iff.mpr hp_m
    have hru : hOrder.reverse.idxOf u = hOrder.length - 1 - hOrder.idxOf u := by
      have hget : hOrder.reverse[hOrder.length - 1 - hOrder.idxOf u]'(by rw [hlen]; omega) = u := by
        rw [List.getElem_reverse]
        have hsub : hOrder.length - 1 - (hOrder.length - 1 - hOrder.idxOf u) = hOrder.idxOf u := by omega
        simp only [hsub, List.getElem_idxOf hiu]
      have hi1 : hOrder.reverse.idxOf u < hOrder.reverse.length :=
        List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hu_m)
      exact (List.Nodup.getElem_inj_iff hnd_rev).mp (by rw [List.getElem_idxOf hi1, hget])
    have hrp : hOrder.reverse.idxOf p = hOrder.length - 1 - hOrder.idxOf p := by
      have hget : hOrder.reverse[hOrder.length - 1 - hOrder.idxOf p]'(by rw [hlen]; omega) = p := by
        rw [List.getElem_reverse]
        have hsub : hOrder.length - 1 - (hOrder.length - 1 - hOrder.idxOf p) = hOrder.idxOf p := by omega
        simp only [hsub, List.getElem_idxOf hip]
      have hi1 : hOrder.reverse.idxOf p < hOrder.reverse.length :=
        List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hp_m)
      exact (List.Nodup.getElem_inj_iff hnd_rev).mp (by rw [List.getElem_idxOf hi1, hget])
    omega
  have hstep_fold : ∀ (ls : List (Fin NH.K)) (m : Fin NH.K → Fin D.N),
      ls.Nodup →
      (∀ u p, u ∈ ls → p ∈ ls → NH.forest.parent u = some p → ls.idxOf u < ls.idxOf p) →
      (∀ x, m (NH.leaf x) = x) →
      (∀ u, u ∉ ls → NH.forest.IsAncestor u (NH.leaf (m u))) →
      let mf := (Comp.foldlM
        (fun (f : Fin NH.K → Fin D.N) (u : Fin NH.K) =>
          match hCh u with
          | [] => Comp.emit .arrayRead f
          | c :: _ => Comp.emitN .arrayWrite 2 (Function.update f u (f c))) m ls).val
      (∀ u, NH.forest.IsAncestor u (NH.leaf (mf u))) ∧ (∀ x, mf (NH.leaf x) = x) := by
    intro ls
    induction ls with
    | nil =>
      intro m _ _ hml hma
      rw [Fold.nil_val]
      exact ⟨fun u => hma u (by simp), hml⟩
    | cons u rest ih =>
      intro m hnd hord hml hma
      obtain ⟨hu_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      have hord_rest : ∀ a p, a ∈ rest → p ∈ rest → NH.forest.parent a = some p →
          rest.idxOf a < rest.idxOf p := by
        intro a p ha hp hpar'
        have hlt := hord a p (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hp) hpar'
        have hau : a ≠ u := fun h => hu_not (h ▸ ha)
        have hpu : p ≠ u := fun h => hu_not (h ▸ hp)
        rw [List.idxOf_cons_ne _ hau.symm, List.idxOf_cons_ne _ hpu.symm] at hlt; omega
      cases hcu : hCh u with
      | nil =>
        simp only [Comp.emit_val]
        apply ih m hrest_nd hord_rest hml
        intro v hv
        by_cases hvu : v = u
        · subst hvu
          have hnot_int : NH.isInternal v = false := by
            cases hI : NH.isInternal v with
            | false => rfl
            | true =>
              exfalso
              have hdeg := NH.internal_deg_ge_two v hI
              obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c => NH.forest.parent c = some v).card)
              have hcm : c ∈ hCh v := (hCh_mem v c).mpr (Finset.mem_filter.mp hc).2
              rw [hcu] at hcm; cases hcm
          have hnot : ¬ (v ∉ Set.range NH.leaf) := fun h => by
            have := (NH.isInternal_iff v).mpr h; rw [hnot_int] at this; exact Bool.noConfusion this
          push Not at hnot
          obtain ⟨x, rfl⟩ := hnot
          rw [hml x]; exact NH.forest.isAncestor_refl _
        · exact hma v (fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hvu rfl; exact hv hr)
      | cons c cs =>
        simp only [Comp.emitN_val]
        have hpc : NH.forest.parent c = some u := (hCh_mem u c).mp (by rw [hcu]; exact List.mem_cons_self ..)
        have hne_leaf : ∀ x, u ≠ NH.leaf x := fun x h => NH.leaf_is_leaf x c (h ▸ hpc)
        have hml1 : ∀ x, Function.update m u (m c) (NH.leaf x) = x := fun x => by
          rw [Function.update_of_ne (Ne.symm (hne_leaf x)), hml x]
        have hc_not : c ∉ u :: rest := by
          intro hm
          have hlt := hord c u hm (List.mem_cons_self ..) hpc
          rw [List.idxOf_cons_self] at hlt; omega
        apply ih _ hrest_nd hord_rest hml1
        intro v hv
        by_cases hvu : v = u
        · subst hvu
          rw [Function.update_self]
          exact NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hpc) (hma c hc_not)
        · rw [Function.update_of_ne hvu]
          exact hma v (fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hvu rfl; exact hv hr)
  have hall := hstep_fold hOrder.reverse m0 hnd_rev
    (fun u p _ _ hp => hrev_par u p hp) hm0_leaf
    (fun u hu => absurd (List.mem_reverse.mpr (hperm.mem_iff.mpr (List.mem_finRange u))) hu)
  have hc1 : (Comp.foldlM (fun (m : Fin NH.K → Fin D.N) (x : Fin D.N) =>
      Comp.emit .arrayWrite (Function.update m (NH.leaf x) x))
      (fun _ => ⟨0, hN⟩) (List.finRange D.N)).cost ≤ 6 * D.N + 1 := by
    have h := Comp.foldlM_cost_le
      (fun (m : Fin NH.K → Fin D.N) (x : Fin D.N) =>
        Comp.emit .arrayWrite (Function.update m (NH.leaf x) x))
      1 (fun _ _ => by simp) (fun _ => ⟨0, hN⟩) (List.finRange D.N)
    simpa [List.length_finRange] using h
  have hc2 : (Comp.foldlM (fun (m : Fin NH.K → Fin D.N) (u : Fin NH.K) =>
      match hCh u with
      | [] => Comp.emit .arrayRead m
      | c :: _ => Comp.emitN .arrayWrite 2 (Function.update m u (m c))) m0 hOrder.reverse).cost ≤ 7 * NH.K + 1 := by
    have h := Comp.foldlM_cost_le
      (fun (m : Fin NH.K → Fin D.N) (u : Fin NH.K) =>
        match hCh u with
        | [] => Comp.emit .arrayRead m
        | c :: _ => Comp.emitN .arrayWrite 2 (Function.update m u (m c)))
      2 (fun m u => by cases hCh u <;> simp) m0 hOrder.reverse
    rw [List.length_reverse, hperm.length_eq, List.length_finRange] at h; exact h
  refine ⟨hall.1, hall.2, ?_⟩
  unfold computeProvRep
  simp only [Comp.bind_cost']
  change (Comp.foldlM (fun (m : Fin NH.K → Fin D.N) (x : Fin D.N) =>
      Comp.emit .arrayWrite (Function.update m (NH.leaf x) x))
      (fun _ => ⟨0, hN⟩) (List.finRange D.N)).cost +
    (Comp.foldlM (fun (m : Fin NH.K → Fin D.N) (u : Fin NH.K) =>
      match hCh u with
      | [] => Comp.emit .arrayRead m
      | c :: _ => Comp.emitN .arrayWrite 2 (Function.update m u (m c))) m0 hOrder.reverse).cost ≤ 6 * D.N + 7 * NH.K + 2
  omega

/-- Bucket a list `xs` by key `bucket : α → Option (Fin k)` preserving list order
(by reversing `xs` and prepending to each bucket). Cost `≤ 3 * xs.length`. -/
private def bucketByOption {α : Type} {k : ℕ} (bucket : α → Option (Fin k)) (xs : List α) :
    Comp (Fin k → List α) :=
  Comp.bind (reverseComp xs) fun rev =>
    Comp.foldlM
      (fun (bkts : Fin k → List α) (a : α) =>
        match bucket a with
        | none => Comp.emit .arrayRead bkts
        | some j => Comp.emitN .arrayWrite 2 (Function.update bkts j (a :: bkts j)))
      (fun _ => [])
      rev

private theorem bucketByOption_spec {α : Type} {k : ℕ} (bucket : α → Option (Fin k)) (xs : List α) :
    (∀ j : Fin k, (bucketByOption bucket xs).val j =
      xs.filter fun a => decide (bucket a = some j)) ∧
    (bucketByOption bucket xs).cost ≤ 8 * xs.length + 1 := by
  have hfold : ∀ (ys : List α) (bkts : Fin k → List α) (j : Fin k),
      (Comp.foldlM
        (fun (b : Fin k → List α) (a : α) =>
          match bucket a with
          | none => Comp.emit .arrayRead b
          | some i => Comp.emitN .arrayWrite 2 (Function.update b i (a :: b i))) bkts ys).val j =
      (ys.reverse.filter fun a => decide (bucket a = some j)) ++ bkts j := by
    intro ys
    induction ys with
    | nil => intro bkts j; simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]
    | cons a rest ih =>
      intro bkts j
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', List.reverse_cons, List.filter_append,
        List.filter_cons, List.filter_nil]
      cases hb : bucket a with
      | none =>
        simp only [Comp.emit_val, hb, reduceCtorEq, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.append_nil]
        exact ih bkts j
      | some i =>
        simp only [Comp.emitN_val]
        rw [ih (Function.update bkts i (a :: bkts i)) j]
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          simp [hb]
        · rw [Function.update_of_ne (Ne.symm hij)]
          simp [hb, hij]
  unfold bucketByOption
  simp only [Comp.bind_val', Comp.bind_cost', reverseComp, Comp.emitN_val, Comp.emitN_cost]
  refine ⟨fun j => ?_, ?_⟩
  · have h := hfold xs.reverse (fun _ => []) j
    simpa using h
  · have hc := Comp.foldlM_cost_le
      (fun (b : Fin k → List α) (a : α) =>
        match bucket a with
        | none => Comp.emit .arrayRead b
        | some i => Comp.emitN .arrayWrite 2 (Function.update b i (a :: b i)))
      2 (fun b a => by cases bucket a <;> simp) (fun _ => []) xs.reverse
    rw [List.length_reverse] at hc; omega

/-- Sort children of every internal node by `fPre (provRep c)` in `O(K + N)` ops. -/
private def buildSortedChildren {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N) (provRep : Fin NH.K → Fin D.N) :
    Comp (Fin NH.K → List (Fin NH.K)) :=
  Comp.bind (countingSort D.N (fun c : Fin NH.K => fPre (provRep c)) (List.finRange NH.K)) fun sorted =>
    bucketByOption NH.forest.parent sorted

private theorem buildSortedChildren_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N) (provRep : Fin NH.K → Fin D.N) :
    let sc := (buildSortedChildren NH fPre provRep).val
    (∀ X, (sc X).Nodup) ∧
    (∀ X c, c ∈ sc X ↔ NH.forest.parent c = some X) ∧
    (∀ X, (sc X).Pairwise (fun c1 c2 => (fPre (provRep c1)).val ≤ (fPre (provRep c2)).val)) ∧
    (buildSortedChildren NH fPre provRep).cost ≤ 15 * NH.K + 7 * D.N + 1 := by
  set sorted := (countingSort D.N (fun c : Fin NH.K => fPre (provRep c)) (List.finRange NH.K)).val
  have hperm : sorted.Perm (List.finRange NH.K) :=
    countingSort_perm D.N (fun c => fPre (provRep c)) (List.finRange NH.K)
  have hnd : sorted.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange NH.K)
  have hsort : sorted.Pairwise (fun c1 c2 => (fPre (provRep c1)).val ≤ (fPre (provRep c2)).val) :=
    countingSort_sorted D.N (fun c => fPre (provRep c)) (List.finRange NH.K)
  have hb := bucketByOption_spec NH.forest.parent sorted
  unfold buildSortedChildren
  simp only [Comp.bind_val', Comp.bind_cost']
  refine ⟨fun X => ?_, fun X c => ?_, fun X => ?_, ?_⟩
  · rw [hb.1 X]; exact hnd.filter _
  · rw [hb.1 X, List.mem_filter]; simp [hperm.mem_iff.mpr (List.mem_finRange c)]
  · rw [hb.1 X]; exact hsort.filter _
  · have hc1 := countingSort_cost_le D.N (fun c : Fin NH.K => fPre (provRep c)) (List.finRange NH.K)
    have hc2 := hb.2
    rw [List.length_finRange] at hc1
    rw [hperm.length_eq, List.length_finRange] at hc2
    change (countingSort D.N (fun c : Fin NH.K => fPre (provRep c)) (List.finRange NH.K)).cost +
      (bucketByOption NH.forest.parent sorted).cost ≤ _
    omega

/-- Sort outgoing light arcs per child `c` by `fPre (D.src a.e)` in `O(M + N)` ops. -/
private def buildSortedOutLight {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N)
    (lightArcs : List (LightArcRec NH.K D.M)) :
    Comp (Fin NH.K → List (LightArcRec NH.K D.M)) :=
  Comp.bind (countingSort D.N (fun a : LightArcRec NH.K D.M => fPre (D.src a.e)) lightArcs) fun sorted =>
    bucketByOption (fun a => some a.c1) sorted

private theorem buildSortedOutLight_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N)
    (lightArcs : List (LightArcRec NH.K D.M)) :
    let ol := (buildSortedOutLight NH fPre lightArcs).val
    (∀ c a, a ∈ ol c ↔ a ∈ lightArcs ∧ a.c1 = c) ∧
    (∀ c, (ol c).Pairwise (fun a1 a2 => (fPre (D.src a1.e)).val ≤ (fPre (D.src a2.e)).val)) ∧
    (∑ c : Fin NH.K, (ol c).length) = lightArcs.length ∧
    (buildSortedOutLight NH fPre lightArcs).cost ≤ 15 * lightArcs.length + 7 * D.N + 1 := by
  set sorted := (countingSort D.N (fun a : LightArcRec NH.K D.M => fPre (D.src a.e)) lightArcs).val
  have hperm := countingSort_perm D.N (fun a : LightArcRec NH.K D.M => fPre (D.src a.e)) lightArcs
  have hsort := countingSort_sorted D.N (fun a : LightArcRec NH.K D.M => fPre (D.src a.e)) lightArcs
  have hb := bucketByOption_spec (fun a : LightArcRec NH.K D.M => some a.c1) sorted
  unfold buildSortedOutLight
  simp only [Comp.bind_val', Comp.bind_cost']
  refine ⟨fun c a => ?_, fun c => ?_, ?_, ?_⟩
  · change a ∈ (bucketByOption (fun a => some a.c1) sorted).val c ↔ _
    rw [hb.1 c, List.mem_filter]
    simp only [Option.some.injEq, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hperm.mem_iff.mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hperm.mem_iff.mpr h1, h2⟩⟩
  · change ((bucketByOption (fun a => some a.c1) sorted).val c).Pairwise _
    rw [hb.1 c]; exact hsort.filter _
  · change (∑ c : Fin NH.K, ((bucketByOption (fun a => some a.c1) sorted).val c).length) = _
    have hsum_filt : ∀ (ls : List (LightArcRec NH.K D.M)),
        (∑ c : Fin NH.K, (ls.filter fun a => decide (some a.c1 = some c)).length) = ls.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons a rest ih =>
        simp only [List.filter_cons, List.length_cons]
        have hsplit : (∑ c : Fin NH.K, (if decide (some a.c1 = some c) = true then
            (rest.filter fun x => decide (some x.c1 = some c)).length + 1
            else (rest.filter fun x => decide (some x.c1 = some c)).length)) =
            (∑ c : Fin NH.K, (rest.filter fun x => decide (some x.c1 = some c)).length) + 1 := by
          have hite : ∀ c : Fin NH.K,
              (if decide (some a.c1 = some c) = true then
                (rest.filter fun x => decide (some x.c1 = some c)).length + 1
                else (rest.filter fun x => decide (some x.c1 = some c)).length) =
              (rest.filter fun x => decide (some x.c1 = some c)).length +
                (if c = a.c1 then 1 else 0) := by
            intro c
            by_cases h : c = a.c1
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hite]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hlen_c : ∀ c : Fin NH.K,
            (if decide (some a.c1 = some c) = true then
              a :: rest.filter (fun x => decide (some x.c1 = some c))
              else rest.filter (fun x => decide (some x.c1 = some c))).length =
            if decide (some a.c1 = some c) = true then
              (rest.filter (fun x => decide (some x.c1 = some c))).length + 1
            else (rest.filter (fun x => decide (some x.c1 = some c))).length := by
          intro c; split_ifs <;> simp
        simp_rw [hlen_c]
        rw [hsplit, ih]
    simp_rw [hb.1]
    rw [hsum_filt sorted, hperm.length_eq]
  · have hc1 := countingSort_cost_le D.N (fun a : LightArcRec NH.K D.M => fPre (D.src a.e)) lightArcs
    have hc2 := hb.2
    rw [hperm.length_eq] at hc2
    change (countingSort D.N (fun a : LightArcRec NH.K D.M => fPre (D.src a.e)) lightArcs).cost +
      (bucketByOption (fun a => some a.c1) sorted).cost ≤ _
    omega

/-- Items for the two-pass stable radix sweep computing `O(1)` cyclic start indices. -/
private inductive SweepItem (K M N : ℕ) where
  | provEntry (c : Fin K) (pre : Fin N)
  | arcEntry (c : Fin K) (pre : Fin N) (e : Fin M)
  | tail (c : Fin K) (pre : Fin N) (idx : ℕ)

private def SweepItem.child {K M N : ℕ} : SweepItem K M N → Fin K
  | .provEntry c _ => c
  | .arcEntry c _ _ => c
  | .tail c _ _ => c

private def SweepItem.pre {K M N : ℕ} : SweepItem K M N → Fin N
  | .provEntry _ p => p
  | .arcEntry _ p _ => p
  | .tail _ p _ => p

/-- Build tail sweep items `(c, fPre (src a.e), idx)` from `outLight c` in order `0, 1, ...`. -/
private def buildChildTailItems {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N) (c : Fin NH.K) (idx : ℕ) :
    List (LightArcRec NH.K D.M) → Comp (List (SweepItem NH.K D.M D.N))
  | [] => Comp.pure []
  | a :: rest =>
    Comp.bind (buildChildTailItems NH fPre c (idx + 1) rest) fun tl =>
      Comp.emit .arrayWrite (.tail c (fPre (D.src a.e)) idx :: tl)

private theorem buildChildTailItems_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N) (c : Fin NH.K) :
    ∀ (idx : ℕ) (ls : List (LightArcRec NH.K D.M)),
      (buildChildTailItems NH fPre c idx ls).val =
        (List.range ls.length).attach.map (fun j =>
          SweepItem.tail c (fPre (D.src (ls[j.1]'(List.mem_range.mp j.2)).e)) (idx + j.1)) ∧
      (buildChildTailItems NH fPre c idx ls).val.length = ls.length ∧
      (buildChildTailItems NH fPre c idx ls).cost = ls.length := by
  intro idx ls
  induction ls generalizing idx with
  | nil => simp [buildChildTailItems]
  | cons a rest ih =>
    have hrec := ih (idx + 1)
    simp only [buildChildTailItems, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
      List.length_cons]
    refine ⟨?_, by rw [hrec.2.1], by omega⟩
    rw [hrec.1]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ i' =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_attach, List.getElem_range]
        congr 1; omega

/-- Compute `O(1)` cyclic start indices `(provStart, arcStart)` for all provisional
representatives and incoming light arcs in `O(M + N)` ops using two-pass `countingSort`. -/
private def computeCyclicStarts {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N)
    (provRep : Fin NH.K → Fin D.N)
    (lightArcs : List (LightArcRec NH.K D.M))
    (outLight : Fin NH.K → List (LightArcRec NH.K D.M)) :
    Comp ((Fin NH.K → ℕ) × (Fin D.M → ℕ)) :=
  -- Build entries first, then tails, so stability puts entries BEFORE tails at equal `(c, pre)`.
  Comp.bind
    (Comp.foldlM
      (fun acc c => Comp.emit .arrayWrite (.provEntry c (fPre (provRep c)) :: acc))
      [] (List.finRange NH.K)) fun provItems =>
  Comp.bind
    (Comp.foldlM
      (fun acc a => Comp.emit .arrayWrite (.arcEntry a.c2 (fPre (D.dst a.e)) a.e :: acc))
      provItems lightArcs) fun entryItems =>
  Comp.bind
    (Comp.foldlM
      (fun acc c =>
        Comp.bind (buildChildTailItems NH fPre c 0 (outLight c)) fun ts =>
          Comp.pure (acc ++ ts))
      [] (List.finRange NH.K)) fun tailItems =>
  let allItems := entryItems ++ tailItems
  Comp.bind (countingSort D.N SweepItem.pre allItems) fun pass1 =>
  Comp.bind (countingSort NH.K SweepItem.child pass1) fun pass2 =>
  Comp.bind (reverseComp pass2) fun revPass =>
  Comp.bind
    (Comp.foldlM
      (fun (st : (Option (Fin NH.K) × ℕ) × ((Fin NH.K → ℕ) × (Fin D.M → ℕ)))
           (it : SweepItem NH.K D.M D.N) =>
        let curC := st.1.1
        let nxt := if curC = some it.child then st.1.2 else 0
        match it with
        | .tail c _ idx => Comp.emit .arrayWrite ((some c, idx), st.2)
        | .provEntry c _ => Comp.emitN .arrayWrite 2 ((some c, nxt), (Function.update st.2.1 c nxt, st.2.2))
        | .arcEntry c _ e => Comp.emitN .arrayWrite 2 ((some c, nxt), (st.2.1, Function.update st.2.2 e nxt)))
      ((none, 0), (fun _ => 0, fun _ => 0))
      revPass) fun res =>
  Comp.pure res.2

/-- Mathematical cyclic start index for entry preorder `q` in sorted list `ol`. -/
private def cyclicStartSpec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N)
    (ol : List (LightArcRec NH.K D.M)) (q : ℕ) : ℕ :=
  match ol.findIdx? (fun a => decide (q ≤ (fPre (D.src a.e)).val)) with
  | none => 0
  | some k => k

private theorem cyclicStartSpec_lt {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N)
    (ol : List (LightArcRec NH.K D.M)) (q : ℕ) (hne : 0 < ol.length) :
    cyclicStartSpec NH fPre ol q < ol.length := by
  unfold cyclicStartSpec
  cases h : ol.findIdx? (fun a => decide (q ≤ (fPre (D.src a.e)).val)) with
  | none => exact hne
  | some k =>
    have := List.findIdx?_eq_some_iff_getElem.mp h
    exact this.1

private theorem cyclicStartSpec_rotate_sorted {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N)
    (ol : List (LightArcRec NH.K D.M))
    (hsort : ol.Pairwise (fun a1 a2 => (fPre (D.src a1.e)).val ≤ (fPre (D.src a2.e)).val))
    (x : Fin D.N) :
    let k := cyclicStartSpec NH fPre ol (fPre x).val
    ∃ l1 l2 : List (Fin D.N),
      l2 ++ l1 = x :: (ol.drop k ++ ol.take k).map (fun a => D.src a.e) ∧
      (l1 ++ l2).Pairwise (fun u v => (fPre u).val ≤ (fPre v).val) := by
  intro k
  unfold k cyclicStartSpec
  cases hf : ol.findIdx? (fun a => decide ((fPre x).val ≤ (fPre (D.src a.e)).val)) with
  | none =>
    refine ⟨ol.map (fun a => D.src a.e), [x], ?_, ?_⟩
    · simp
    · rw [List.pairwise_append]
      refine ⟨by rw [List.pairwise_map]; exact hsort, List.pairwise_singleton _ _, ?_⟩
      intro u hu v hv
      rw [List.mem_singleton] at hv; subst hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      have hnone := List.findIdx?_eq_none_iff.mp hf a ha
      simp only [decide_eq_false_iff_not, not_le] at hnone
      exact le_of_lt hnone
  | some idx =>
    have ⟨hidx_lt, hidx_sat, hidx_prev⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    have hsat : (fPre x).val ≤ (fPre (D.src (ol[idx]'hidx_lt).e)).val := of_decide_eq_true hidx_sat
    refine ⟨(ol.take idx).map (fun a => D.src a.e), x :: (ol.drop idx).map (fun a => D.src a.e), ?_, ?_⟩
    · simp [List.map_append]
    · rw [List.pairwise_append]
      refine ⟨by rw [List.pairwise_map]; exact hsort.take, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, by rw [List.pairwise_map]; exact hsort.drop⟩
        intro u hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ha
        rw [List.length_drop] at hj
        rw [List.getElem_drop] at hjeq
        rw [← hjeq]
        rcases lt_or_eq_of_le (Nat.le_add_right idx j) with hlt | heq'
        · exact le_trans hsat (List.pairwise_iff_getElem.mp hsort idx (idx + j) hidx_lt (by omega) hlt)
        · have hj0 : j = 0 := by omega
          subst hj0; simpa using hsat
      · intro u hu v hv
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ha
        rw [List.length_take] at hj
        rw [List.getElem_take] at hjeq
        have hj_lt : j < idx := by omega
        have hprev : (fPre (D.src (ol[j]'(by omega)).e)).val < (fPre x).val := by
          have hp := hidx_prev j hj_lt
          simp only [decide_eq_true_eq, not_le] at hp; exact hp
        rw [← hjeq]
        rcases List.mem_cons.mp hv with rfl | hvd
        · exact le_of_lt hprev
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hvd
          obtain ⟨j2, hj2, hjeq2⟩ := List.mem_iff_getElem.mp hb
          rw [List.length_drop] at hj2
          rw [List.getElem_drop] at hjeq2
          rw [← hjeq2]
          exact List.pairwise_iff_getElem.mp hsort j (idx + j2) (by omega) (by omega) (by omega)

/-- Any subsequence `ys` of `l2_tail ++ l1` splits cleanly so `(ys1 ++ x :: ys2)` is sorted
whenever `l1 ++ (x :: l2_tail)` is sorted! -/
private theorem sublist_of_cyclic_sorted {α : Type*} (R : α → α → Prop)
    {x : α} {l1 l2_tail ys : List α}
    (hsub : ys.Sublist (l2_tail ++ l1))
    (hsort : (l1 ++ (x :: l2_tail)).Pairwise R) :
    ∃ ys1 ys2 : List α,
      (x :: ys2) ++ ys1 = x :: ys ∧
      (ys1 ++ (x :: ys2)).Pairwise R := by
  obtain ⟨ys2, ys1, hys_eq, hsub2, hsub1⟩ := List.sublist_append_iff.mp hsub
  refine ⟨ys1, ys2, by simp [hys_eq], ?_⟩
  have hsub_all : (ys1 ++ (x :: ys2)).Sublist (l1 ++ (x :: l2_tail)) :=
    List.Sublist.append hsub1 (List.Sublist.cons_cons x hsub2)
  exact hsort.sublist hsub_all

private theorem filter_eq_singleton_of_nodup {α : Type*} [DecidableEq α]
    {L : List α} {x : α} (hnd : L.Nodup) (hm : x ∈ L) :
    L.filter (fun y => decide (y = x)) = [x] := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
  have hnot1 : x ∉ l1 := fun h => (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_cons_self ..) rfl
  have hnot2 : x ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  simp only [List.filter_append, List.filter_cons, decide_true, ↓reduceIte]
  have h1 : l1.filter (fun y => decide (y = x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun y hy h => hnot1 (of_decide_eq_true h ▸ hy))
  have h2 : l2.filter (fun y => decide (y = x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun y hy h => hnot2 (of_decide_eq_true h ▸ hy))
  rw [h1, h2]
  simp

private theorem computeCyclicStarts_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fPre : Fin D.N → Fin D.N)
    (provRep : Fin NH.K → Fin D.N)
    (lightArcs : List (LightArcRec NH.K D.M))
    (harc_nd : (lightArcs.map (·.e)).Nodup)
    (outLight : Fin NH.K → List (LightArcRec NH.K D.M))
    (hol_mem : ∀ c a, a ∈ outLight c ↔ a ∈ lightArcs ∧ a.c1 = c)
    (hol_sort : ∀ c, (outLight c).Pairwise (fun a1 a2 => (fPre (D.src a1.e)).val ≤ (fPre (D.src a2.e)).val))
    (hol_sum : (∑ c : Fin NH.K, (outLight c).length) = lightArcs.length) :
    let res := (computeCyclicStarts NH fPre provRep lightArcs outLight).val
    (∀ c : Fin NH.K, res.1 c = cyclicStartSpec NH fPre (outLight c) (fPre (provRep c)).val) ∧
    (∀ a ∈ lightArcs, res.2 a.e = cyclicStartSpec NH fPre (outLight a.c2) (fPre (D.dst a.e)).val) ∧
    (computeCyclicStarts NH fPre provRep lightArcs outLight).cost ≤
      60 * NH.K + 85 * lightArcs.length + 10 * D.N + 4 := by
  -- Track lengths and exact item contents of the three list builds
  have hprov_build : ∀ (cs : List (Fin NH.K)) (acc : List (SweepItem NH.K D.M D.N)),
      (Comp.foldlM (fun a c => Comp.emit .arrayWrite (.provEntry c (fPre (provRep c)) :: a)) acc cs).val =
        (cs.reverse.map fun c => SweepItem.provEntry c (fPre (provRep c))) ++ acc ∧
      (Comp.foldlM (fun a c => Comp.emit .arrayWrite (.provEntry c (fPre (provRep c)) :: a)) acc cs).cost =
        6 * cs.length + 1 := by
    intro cs
    induction cs with
    | nil => intro acc; simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]
    | cons c rest ih =>
      intro acc
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
        List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.length_cons]
      have h := ih (.provEntry c (fPre (provRep c)) :: acc)
      exact ⟨by rw [h.1, List.append_assoc]; rfl, by omega⟩
  have harc_build : ∀ (as : List (LightArcRec NH.K D.M)) (acc : List (SweepItem NH.K D.M D.N)),
      (Comp.foldlM (fun a r => Comp.emit .arrayWrite (.arcEntry r.c2 (fPre (D.dst r.e)) r.e :: a)) acc as).val =
        (as.reverse.map fun r => SweepItem.arcEntry r.c2 (fPre (D.dst r.e)) r.e) ++ acc ∧
      (Comp.foldlM (fun a r => Comp.emit .arrayWrite (.arcEntry r.c2 (fPre (D.dst r.e)) r.e :: a)) acc as).cost =
        6 * as.length + 1 := by
    intro as
    induction as with
    | nil => intro acc; simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]
    | cons r rest ih =>
      intro acc
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
        List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.length_cons]
      have h := ih (.arcEntry r.c2 (fPre (D.dst r.e)) r.e :: acc)
      exact ⟨by rw [h.1, List.append_assoc]; rfl, by omega⟩
  have htail_build : ∀ (cs : List (Fin NH.K)) (acc : List (SweepItem NH.K D.M D.N)),
      (Comp.foldlM (fun a c =>
        Comp.bind (buildChildTailItems NH fPre c 0 (outLight c)) fun ts => Comp.pure (a ++ ts)) acc cs).val =
        acc ++ cs.flatMap (fun c => (buildChildTailItems NH fPre c 0 (outLight c)).val) ∧
      (Comp.foldlM (fun a c =>
        Comp.bind (buildChildTailItems NH fPre c 0 (outLight c)) fun ts => Comp.pure (a ++ ts)) acc cs).cost =
        (cs.map fun c => (outLight c).length).sum + 5 * cs.length + 1 := by
    intro cs
    induction cs with
    | nil => intro acc; simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]
    | cons c rest ih =>
      intro acc
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost,
        List.flatMap_cons, List.map_cons, List.sum_cons, List.length_cons]
      have h1 := buildChildTailItems_spec NH fPre c 0 (outLight c)
      have h2 := ih (acc ++ (buildChildTailItems NH fPre c 0 (outLight c)).val)
      exact ⟨by rw [h2.1, List.append_assoc], by omega⟩
  set provItems := (Comp.foldlM
    (fun acc c => Comp.emit .arrayWrite (SweepItem.provEntry c (fPre (provRep c)) :: acc))
    [] (List.finRange NH.K)).val
  set entryItems := (Comp.foldlM
    (fun acc a => Comp.emit .arrayWrite (SweepItem.arcEntry a.c2 (fPre (D.dst a.e)) a.e :: acc))
    provItems lightArcs).val
  set tailItems := (Comp.foldlM
    (fun acc c =>
      Comp.bind (buildChildTailItems NH fPre c 0 (outLight c)) fun ts =>
        Comp.pure (acc ++ ts))
    [] (List.finRange NH.K)).val
  set allItems := entryItems ++ tailItems
  set pass1 := (countingSort D.N SweepItem.pre allItems).val
  set pass2 := (countingSort NH.K SweepItem.child pass1).val
  set revPass := (reverseComp pass2).val
  have hprov_eq : provItems = (List.finRange NH.K).reverse.map fun c => SweepItem.provEntry c (fPre (provRep c)) := by
    simpa [provItems] using (hprov_build (List.finRange NH.K) []).1
  have hentry_eq : entryItems =
      (lightArcs.reverse.map fun a => SweepItem.arcEntry a.c2 (fPre (D.dst a.e)) a.e) ++ provItems := by
    dsimp only [entryItems]; exact (harc_build lightArcs provItems).1
  have htail_eq : tailItems =
      (List.finRange NH.K).flatMap (fun c => (buildChildTailItems NH fPre c 0 (outLight c)).val) := by
    simpa [tailItems] using (htail_build (List.finRange NH.K) []).1
  have hsum_list : ((List.finRange NH.K).map fun c => (outLight c).length).sum = lightArcs.length := by
    rw [← hol_sum]
    have hfin : (List.finRange NH.K).toFinset = Finset.univ := by ext c; simp [List.mem_finRange]
    rw [← hfin]
    have hgen : ∀ (ls : List (Fin NH.K)), ls.Nodup → (ls.map fun c => (outLight c).length).sum =
        ∑ c ∈ ls.toFinset, (outLight c).length := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd; obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih htl]
    exact hgen (List.finRange NH.K) (List.nodup_finRange NH.K)
  have hall_len : allItems.length = NH.K + 2 * lightArcs.length := by
    have hp_len : provItems.length = NH.K := by rw [hprov_eq]; simp
    have he_len : entryItems.length = lightArcs.length + NH.K := by
      rw [hentry_eq, List.length_append, hp_len]; simp
    have ht_len : tailItems.length = lightArcs.length := by
      rw [htail_eq, List.length_flatMap]
      have : (List.finRange NH.K).map (fun c => (buildChildTailItems NH fPre c 0 (outLight c)).val.length) =
          (List.finRange NH.K).map (fun c => (outLight c).length) := by
        apply List.map_congr_left
        intro c _; exact (buildChildTailItems_spec NH fPre c 0 (outLight c)).2.1
      rw [this, hsum_list]
    dsimp only [allItems]; rw [List.length_append, he_len, ht_len]; omega
  -- Key structural facts about `revPass = pass2.reverse`:
  -- 1. `pass2` is sorted by `SweepItem.child`, so `revPass` is sorted in DECREASING `child` order.
  -- 2. Within each child `c`, `pass2.filter (child = c) = pass1.filter (child = c)` (by `countingSort_stable`!).
  -- 3. `pass1` is sorted by `pre`, and at equal `pre`, `entryItems` precede `tailItems`, and within `tailItems`
  --    for child `c`, tails appear in increasing `idx = 0, 1, ..., (outLight c).length - 1`!
  -- 4. Therefore in `revPass`, items of child `c` form a contiguous block in DECREASING `pre` order,
  --    with tails BEFORE entries at equal `pre`, and tails in DECREASING `idx` order!
  let sweepStep : ((Option (Fin NH.K) × ℕ) × ((Fin NH.K → ℕ) × (Fin D.M → ℕ))) →
      SweepItem NH.K D.M D.N →
      Comp ((Option (Fin NH.K) × ℕ) × ((Fin NH.K → ℕ) × (Fin D.M → ℕ))) :=
    fun st it =>
      let curC := st.1.1
      let nxt := if curC = some it.child then st.1.2 else 0
      match it with
      | .tail c _ idx => Comp.emit .arrayWrite ((some c, idx), st.2)
      | .provEntry c _ => Comp.emitN .arrayWrite 2 ((some c, nxt), (Function.update st.2.1 c nxt, st.2.2))
      | .arcEntry c _ e => Comp.emitN .arrayWrite 2 ((some c, nxt), (st.2.1, Function.update st.2.2 e nxt))
  -- General sweep invariant on any list `ls` grouped by `child` (if `it1, it2` have same child `c`, every item between them has child `c`)
  have hrev_eq : revPass = pass2.reverse := rfl
  have hpass1_perm : pass1.Perm allItems := countingSort_perm D.N SweepItem.pre allItems
  have hpass1_sort : pass1.Pairwise (fun a b => a.pre.val ≤ b.pre.val) :=
    countingSort_sorted D.N SweepItem.pre allItems
  have hpass2_perm : pass2.Perm pass1 := countingSort_perm NH.K SweepItem.child pass1
  have hpass2_sort : pass2.Pairwise (fun a b => a.child.val ≤ b.child.val) :=
    countingSort_sorted NH.K SweepItem.child pass1
  have hrev_sort_child : revPass.Pairwise (fun a b => b.child.val ≤ a.child.val) := by
    rw [hrev_eq, List.pairwise_reverse]; exact hpass2_sort
  -- For any child `c`, `revPass.filter (child = c) = (pass1.filter (child = c)).reverse`
  have hrev_child_block : ∀ c : Fin NH.K,
      revPass.filter (fun it => decide (it.child = c)) =
        (pass1.filter (fun it => decide (it.child = c))).reverse := by
    intro c
    rw [hrev_eq, List.filter_reverse]
    congr 1
    exact countingSort_stable NH.K SweepItem.child pass1 c
  -- Exact characterization of what `sweepStep` produces for any entry in `ls`:
  -- When `ls` is sorted by decreasing `child`, for every `i < ls.length`:
  --   if `ls[i] = provEntry c q` (and no later `provEntry c _`), final `res.1 c` is the `idx` of the LAST `.tail c _ idx`
  --   at index `< i` (or `0` if none)! Same for `arcEntry c q e`!
  have hsweep_fold : ∀ (ls : List (SweepItem NH.K D.M D.N))
      (st : (Option (Fin NH.K) × ℕ) × ((Fin NH.K → ℕ) × (Fin D.M → ℕ))),
      ls.Pairwise (fun a b => b.child.val ≤ a.child.val) →
      (∀ c, st.1.1 = some c → ∀ it ∈ ls, it.child.val ≤ c.val) →
      let out := (Comp.foldlM sweepStep st ls).val
      -- For every `provEntry c q` at unique position in `ls`:
      (∀ (i : ℕ) (hi : i < ls.length) (c : Fin NH.K) (q : Fin D.N),
        ls[i]'hi = .provEntry c q →
        (∀ j (hj : j < ls.length), i < j → ∀ q', ls[j]'hj ≠ .provEntry c q') →
        out.2.1 c =
          match ((ls.take i).filter (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)).getLast? with
          | some (.tail _ _ idx) => idx
          | _ => if st.1.1 = some c then st.1.2 else 0) ∧
      (∀ (i : ℕ) (hi : i < ls.length) (c : Fin NH.K) (q : Fin D.N) (e : Fin D.M),
        ls[i]'hi = .arcEntry c q e →
        (∀ j (hj : j < ls.length), i < j → ∀ c' q', ls[j]'hj ≠ .arcEntry c' q' e) →
        out.2.2 e =
          match ((ls.take i).filter (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)).getLast? with
          | some (.tail _ _ idx) => idx
          | _ => if st.1.1 = some c then st.1.2 else 0) ∧
      (∀ c, (∀ q, .provEntry c q ∉ ls) → out.2.1 c = st.2.1 c) ∧
      (∀ e, (∀ c q, .arcEntry c q e ∉ ls) → out.2.2 e = st.2.2 e) := by
    intro ls
    induction ls with
    | nil =>
      intro st _ _
      rw [Fold.nil_val]
      exact ⟨(fun i hi => by cases hi), (fun i hi => by cases hi), (fun _ _ => rfl), fun _ _ => rfl⟩
    | cons hd tl ih =>
      intro st hsort hst_ge
      obtain ⟨hhd_ge, htl_sort⟩ := List.pairwise_cons.mp hsort
      have hnxt_eq : (sweepStep st hd).val.1.1 = some hd.child := by
        cases hd <;> rfl
      have hst'_ge : ∀ c, (sweepStep st hd).val.1.1 = some c → ∀ it ∈ tl, it.child.val ≤ c.val := by
        intro c hc it hit
        rw [hnxt_eq] at hc; cases Option.some.inj hc
        exact hhd_ge it hit
      have hrec := ih (sweepStep st hd).val htl_sort hst'_ge
      have hmatch_tail : ∀ (l : List (SweepItem NH.K D.M D.N)) (x : SweepItem NH.K D.M D.N),
          (x :: l).getLast? = match l.getLast? with | some y => some y | none => some x := by
        intro l x
        cases l with
        | nil => rfl
        | cons a tl2 => simp [List.getLast?_cons]
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi c q hget huniq
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hget
          subst hget
          have hnot_in : ∀ q', SweepItem.provEntry c q' ∉ tl := by
            intro q' hm
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
            exact huniq (j + 1) (by simp; omega) (by omega) q' (by simpa using hjeq)
          rw [hrec.2.2.1 c hnot_in]
          by_cases hst_c : st.1.1 = some c <;> simp [sweepStep, SweepItem.child, hst_c]
        | succ i' =>
          simp only [List.getElem_cons_succ] at hget
          have huniq' : ∀ j (hj : j < tl.length), i' < j → ∀ q', tl[j]'hj ≠ .provEntry c q' :=
            fun j hj hlt q' => huniq (j + 1) (by simp; omega) (by omega) q'
          have hr := hrec.1 i' (by simp at hi; omega) c q hget huniq'
          rw [hr]
          simp only [List.take_succ_cons, List.filter_cons]
          cases hhd : hd with
          | tail c0 p0 idx0 =>
            by_cases hc0 : c0 = c
            · subst hc0
              simp only [decide_true, ↓reduceIte, hmatch_tail, sweepStep, SweepItem.child,
                Comp.emit_val, ↓reduceIte]
              cases hgl : ((tl.take i').filter (fun it => match it with | .tail c' _ _ => decide (c' = c0) | _ => false)).getLast? with
              | none => rfl
              | some y =>
                cases y with
                | tail _ _ _ => rfl
                | provEntry _ _ => exfalso; have hm := List.mem_filter.mp (List.mem_of_getLast? hgl); simp at hm
                | arcEntry _ _ _ => exfalso; have hm := List.mem_filter.mp (List.mem_of_getLast? hgl); simp at hm
            · simp only [decide_eq_false hc0, Bool.false_eq_true, ↓reduceIte]
              have hne_st : st.1.1 ≠ some c := by
                intro hst_c
                have h1 : c0.val ≤ c.val := by
                  have := hst_ge c hst_c hd (List.mem_cons_self ..); rw [hhd] at this; exact this
                have h2 : c.val ≤ c0.val := by
                  have := hhd_ge (tl[i']'(by simp at hi; omega)) (List.getElem_mem _)
                  rw [hhd, hget] at this; exact this
                exact hc0 (Fin.ext (le_antisymm h1 h2))
              have hne_sw : (sweepStep st (.tail c0 p0 idx0)).val.1.1 ≠ some c := by
                simp [sweepStep, SweepItem.child, hc0]
              simp [hne_st, hne_sw]
          | provEntry c0 p0 =>
            simp only [Bool.false_eq_true, ↓reduceIte, sweepStep, SweepItem.child]
            by_cases hc0 : c0 = c
            · subst hc0; by_cases hst_c : st.1.1 = some c0 <;> simp [hst_c]
            · have hne_st : st.1.1 ≠ some c := by
                intro hst_c
                have h1 : c0.val ≤ c.val := by
                  have := hst_ge c hst_c hd (List.mem_cons_self ..); rw [hhd] at this; exact this
                have h2 : c.val ≤ c0.val := by
                  have := hhd_ge (tl[i']'(by simp at hi; omega)) (List.getElem_mem _)
                  rw [hhd, hget] at this; exact this
                exact hc0 (Fin.ext (le_antisymm h1 h2))
              simp [hc0, hne_st]
          | arcEntry c0 p0 e0 =>
            simp only [Bool.false_eq_true, ↓reduceIte, sweepStep, SweepItem.child]
            by_cases hc0 : c0 = c
            · subst hc0; by_cases hst_c : st.1.1 = some c0 <;> simp [hst_c]
            · have hne_st : st.1.1 ≠ some c := by
                intro hst_c
                have h1 : c0.val ≤ c.val := by
                  have := hst_ge c hst_c hd (List.mem_cons_self ..); rw [hhd] at this; exact this
                have h2 : c.val ≤ c0.val := by
                  have := hhd_ge (tl[i']'(by simp at hi; omega)) (List.getElem_mem _)
                  rw [hhd, hget] at this; exact this
                exact hc0 (Fin.ext (le_antisymm h1 h2))
              simp [hc0, hne_st]
      · intro i hi c q e hget huniq
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hget
          subst hget
          have hnot_in : ∀ c' q', SweepItem.arcEntry c' q' e ∉ tl := by
            intro c' q' hm
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
            exact huniq (j + 1) (by simp; omega) (by omega) c' q' (by simpa using hjeq)
          rw [hrec.2.2.2 e hnot_in]
          by_cases hst_c : st.1.1 = some c <;> simp [sweepStep, SweepItem.child, hst_c]
        | succ i' =>
          simp only [List.getElem_cons_succ] at hget
          have huniq' : ∀ j (hj : j < tl.length), i' < j → ∀ c' q', tl[j]'hj ≠ .arcEntry c' q' e :=
            fun j hj hlt c' q' => huniq (j + 1) (by simp; omega) (by omega) c' q'
          have hr := hrec.2.1 i' (by simp at hi; omega) c q e hget huniq'
          rw [hr]
          simp only [List.take_succ_cons, List.filter_cons]
          cases hhd : hd with
          | tail c0 p0 idx0 =>
            by_cases hc0 : c0 = c
            · subst hc0
              simp only [decide_true, ↓reduceIte, hmatch_tail, sweepStep, SweepItem.child,
                Comp.emit_val, ↓reduceIte]
              cases hgl : ((tl.take i').filter (fun it => match it with | .tail c' _ _ => decide (c' = c0) | _ => false)).getLast? with
              | none => rfl
              | some y =>
                cases y with
                | tail _ _ _ => rfl
                | provEntry _ _ => exfalso; have hm := List.mem_filter.mp (List.mem_of_getLast? hgl); simp at hm
                | arcEntry _ _ _ => exfalso; have hm := List.mem_filter.mp (List.mem_of_getLast? hgl); simp at hm
            · simp only [decide_eq_false hc0, Bool.false_eq_true, ↓reduceIte]
              have hne_st : st.1.1 ≠ some c := by
                intro hst_c
                have h1 : c0.val ≤ c.val := by
                  have := hst_ge c hst_c hd (List.mem_cons_self ..); rw [hhd] at this; exact this
                have h2 : c.val ≤ c0.val := by
                  have := hhd_ge (tl[i']'(by simp at hi; omega)) (List.getElem_mem _)
                  rw [hhd, hget] at this; exact this
                exact hc0 (Fin.ext (le_antisymm h1 h2))
              have hne_sw : (sweepStep st (.tail c0 p0 idx0)).val.1.1 ≠ some c := by
                simp [sweepStep, SweepItem.child, hc0]
              simp [hne_st, hne_sw]
          | provEntry c0 p0 =>
            simp only [Bool.false_eq_true, ↓reduceIte, sweepStep, SweepItem.child]
            by_cases hc0 : c0 = c
            · subst hc0; by_cases hst_c : st.1.1 = some c0 <;> simp [hst_c]
            · have hne_st : st.1.1 ≠ some c := by
                intro hst_c
                have h1 : c0.val ≤ c.val := by
                  have := hst_ge c hst_c hd (List.mem_cons_self ..); rw [hhd] at this; exact this
                have h2 : c.val ≤ c0.val := by
                  have := hhd_ge (tl[i']'(by simp at hi; omega)) (List.getElem_mem _)
                  rw [hhd, hget] at this; exact this
                exact hc0 (Fin.ext (le_antisymm h1 h2))
              simp [hc0, hne_st]
          | arcEntry c0 p0 e0 =>
            simp only [Bool.false_eq_true, ↓reduceIte, sweepStep, SweepItem.child]
            by_cases hc0 : c0 = c
            · subst hc0; by_cases hst_c : st.1.1 = some c0 <;> simp [hst_c]
            · have hne_st : st.1.1 ≠ some c := by
                intro hst_c
                have h1 : c0.val ≤ c.val := by
                  have := hst_ge c hst_c hd (List.mem_cons_self ..); rw [hhd] at this; exact this
                have h2 : c.val ≤ c0.val := by
                  have := hhd_ge (tl[i']'(by simp at hi; omega)) (List.getElem_mem _)
                  rw [hhd, hget] at this; exact this
                exact hc0 (Fin.ext (le_antisymm h1 h2))
              simp [hc0, hne_st]
      · intro c hnot
        rw [hrec.2.2.1 c (fun q hm => hnot q (List.mem_cons_of_mem _ hm))]
        cases hhd : hd with
        | tail _ _ _ => rfl
        | provEntry c0 p0 =>
          have hne : c ≠ c0 := fun h => hnot p0 (by rw [h, ← hhd]; exact List.mem_cons_self ..)
          simp [sweepStep, Function.update_of_ne hne]
        | arcEntry _ _ _ => rfl
      · intro e hnot
        rw [hrec.2.2.2 e (fun c q hm => hnot c q (List.mem_cons_of_mem _ hm))]
        cases hhd : hd with
        | tail _ _ _ => rfl
        | provEntry _ _ => rfl
        | arcEntry c0 p0 e0 =>
          have hne : e ≠ e0 := fun h => hnot c0 p0 (by rw [h, ← hhd]; exact List.mem_cons_self ..)
          simp [sweepStep, Function.update_of_ne hne]
  -- Helper: in `revPass`, for any entry `ent` at position `i` with `ent.child = c` and `ent.pre = q`,
  -- the last `.tail c _ idx` before index `i` in `revPass` gives `cyclicStartSpec NH fPre (outLight c) q.val`!
  have hrev_tail_match : ∀ (i : ℕ) (hi : i < revPass.length) (c : Fin NH.K) (q : Fin D.N),
      revPass[i]'hi = .provEntry c q ∨ (∃ e, revPass[i]'hi = .arcEntry c q e) →
      (match ((revPass.take i).filter (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)).getLast? with
       | some (.tail _ _ idx) => idx
       | _ => 0) = cyclicStartSpec NH fPre (outLight c) q.val := by
    intro i hi c q hent
    -- First show `pass1` puts every tail of `c` with `pre ≥ q` strictly AFTER `revPass[i]` in `pass1`,
    -- and every tail of `c` with `pre < q` strictly BEFORE `revPass[i]` in `pass1`!
    set blk := pass1.filter (fun it => decide (it.child = c))
    have hblk_rev : revPass.filter (fun it => decide (it.child = c)) = blk.reverse := hrev_child_block c
    -- Every `.tail c p idx` in `allItems` comes from `buildChildTailItems NH fPre c 0 (outLight c)`!
    have htail_in_all : ∀ it, it ∈ allItems → (match it with | .tail c' _ _ => c' = c | _ => False) →
        it ∈ (buildChildTailItems NH fPre c 0 (outLight c)).val := by
      intro it hit htc
      dsimp only [allItems] at hit
      rcases List.mem_append.mp hit with he | ht
      · rw [hentry_eq, List.mem_append, hprov_eq] at he
        rcases he with ha | hp
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact False.elim htc
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact False.elim htc
      · rw [htail_eq, List.mem_flatMap] at ht
        obtain ⟨c0, _, hmem0⟩ := ht
        rw [(buildChildTailItems_spec NH fPre c0 0 (outLight c0)).1] at hmem0
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem0
        dsimp only at htc; subst c0
        rw [(buildChildTailItems_spec NH fPre c 0 (outLight c)).1]
        exact List.mem_map.mpr ⟨j, List.mem_attach _ _, rfl⟩
    have hlist_one : ∀ (L : List (SweepItem NH.K D.M D.N)) (idx : ℕ) (hidx : idx < L.length),
        L.take idx ++ L[idx]'hidx :: L.drop (idx + 1) = L := fun L idx hidx => by
      rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
    have hlist_two : ∀ (L : List (SweepItem NH.K D.M D.N)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a < b → ∃ l1 l2 l3, L = l1 ++ [L[a]'ha] ++ l2 ++ [L[b]'hb] ++ l3 := by
      intro L a b ha hb hlt
      refine ⟨L.take a, (L.drop (a + 1)).take (b - a - 1), L.drop (b + 1), ?_⟩
      have h1 := (hlist_one L a ha).symm
      have hb' : b - a - 1 < (L.drop (a + 1)).length := by rw [List.length_drop]; omega
      have h2 := (hlist_one (L.drop (a + 1)) (b - a - 1) hb').symm
      have hgb : (L.drop (a + 1))[b - a - 1]'hb' = L[b]'hb := by rw [List.getElem_drop]; congr 1; omega
      have hdb : (L.drop (a + 1)).drop (b - a - 1 + 1) = L.drop (b + 1) := by rw [List.drop_drop]; congr 1; omega
      rw [hgb, hdb] at h2; conv_lhs => rw [h1, h2]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hsub_idx : ∀ {L1 L2 : List (SweepItem NH.K D.M D.N)}, L1.Sublist L2 →
        ∀ (u v : ℕ) (hu : u < L1.length) (hv : v < L1.length), u < v →
          ∃ (u' v' : ℕ) (hu' : u' < L2.length) (hv' : v' < L2.length),
            u' < v' ∧ L2[u']'hu' = L1[u]'hu ∧ L2[v']'hv' = L1[v]'hv := by
      intro L1 L2 hs
      induction hs with
      | slnil => intro u _ hu; cases hu
      | cons a _ ih =>
        intro u v hu hv hlt
        obtain ⟨u', v', hu', hv', hlt', h1, h2⟩ := ih u v hu hv hlt
        exact ⟨u' + 1, v' + 1, by simp; omega, by simp; omega, by omega, h1, h2⟩
      | cons_cons a hs' ih =>
        intro u v hu hv hlt
        cases u with
        | zero =>
          cases v with
          | zero => omega
          | succ v' =>
            have hv_mem := List.getElem_mem (by simp at hv; omega : v' < _)
            obtain ⟨v'', hv'', hv''_eq⟩ := List.mem_iff_getElem.mp (hs'.subset hv_mem)
            exact ⟨0, v'' + 1, by simp, by simp; omega, by omega, rfl, by simpa using hv''_eq⟩
        | succ u' =>
          cases v with
          | zero => omega
          | succ v' =>
            obtain ⟨u'', v'', hu'', hv'', hlt'', h1, h2⟩ := ih u' v' (by simp at hu; omega) (by simp at hv; omega) (by omega)
            exact ⟨u'' + 1, v'' + 1, by simp; omega, by simp; omega, by omega, h1, h2⟩
    -- Exact relative order in `pass1` of any entry `(c, q)` and any tail `(.tail c p idx)`!
    have hpass1_rel : ∀ (u v : ℕ) (hu : u < pass1.length) (hv : v < pass1.length) (p : Fin D.N) (idx : ℕ),
        (pass1[u]'hu = .provEntry c q ∨ ∃ e, pass1[u]'hu = .arcEntry c q e) →
        pass1[v]'hv = .tail c p idx →
        (u < v ↔ q.val ≤ p.val) := by
      intro u v hu hv p idx hpu hpv
      have hpu_pre : (pass1[u]'hu).pre = q := by rcases hpu with h | ⟨_, h⟩ <;> simp [h, SweepItem.pre]
      have hpv_pre : (pass1[v]'hv).pre = p := by simp [hpv, SweepItem.pre]
      have hmono := List.pairwise_iff_getElem.mp hpass1_sort
      constructor
      · intro hlt
        have := hmono u v hu hv hlt
        rwa [hpu_pre, hpv_pre] at this
      · intro hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · by_contra hge; push Not at hge
          rcases lt_or_eq_of_le hge with hvu | rfl
          · have := hmono v u hv hu hvu
            rw [hpu_pre, hpv_pre] at this; omega
          · rcases hpu with h | ⟨_, h⟩ <;> rw [h] at hpv <;> cases hpv
        · have hpeq : p = q := Fin.ext heq.symm
          rw [hpeq] at hpv hpv_pre
          -- Equal `pre = q`: by `countingSort_stable`, `pass1.filter (pre = q) = allItems.filter (pre = q)`
          -- where all `entryItems` precede all `tailItems`!
          have hstab := countingSort_stable D.N SweepItem.pre allItems q
          -- Suppose for contradiction `v ≤ u`
          by_contra hge; push Not at hge
          rcases lt_or_eq_of_le hge with hvu | rfl
          · -- Then in `pass1.filter (pre = q)`, `tail` appears before `entry`, contradicting `entryItems ++ tailItems`!
            obtain ⟨l1, l2, l3, hp1_eq⟩ := hlist_two pass1 v u hv hu hvu
            have hfilt_p1 : pass1.filter (fun it => decide (it.pre = q)) =
                l1.filter (fun it => decide (it.pre = q)) ++
                [pass1[v]'hv] ++
                l2.filter (fun it => decide (it.pre = q)) ++
                [pass1[u]'hu] ++
                l3.filter (fun it => decide (it.pre = q)) := by
              conv_lhs => rw [hp1_eq]
              simp [List.filter_append, hpu_pre, hpv_pre, List.append_assoc]
            rw [hfilt_p1] at hstab
            -- In `allItems.filter (pre = q) = entryItems.filter ... ++ tailItems.filter ...`,
            -- no `tail` can precede an `entry`!
            have hno_te : ∀ (A B : List (SweepItem NH.K D.M D.N)),
                (∀ x ∈ A, match x with | .tail _ _ _ => False | _ => True) →
                (∀ x ∈ B, match x with | .tail _ _ _ => True | _ => False) →
                ∀ a b c1 c2 c3, A ++ B = c1 ++ [a] ++ c2 ++ [b] ++ c3 →
                (match a with | .tail _ _ _ => True | _ => False) →
                (match b with | .tail _ _ _ => False | _ => True) → False := by
              intro A B hA hB a b c1 c2 c3 heq ha hb
              have hlen_lt : c1.length < (c1 ++ [a] ++ c2 ++ [b] ++ c3).length := by simp
              have hlen_b : c1.length + 1 + c2.length < (c1 ++ [a] ++ c2 ++ [b] ++ c3).length := by simp; omega
              have hget_a : (A ++ B)[c1.length]'(by rw [heq]; exact hlen_lt) = a := by
                have : (c1 ++ [a] ++ c2 ++ [b] ++ c3)[c1.length]'hlen_lt = a := by
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                  rw [List.getElem_append_right (le_refl _)]; simp
                simpa [heq] using this
              have hget_b : (A ++ B)[c1.length + 1 + c2.length]'(by rw [heq]; exact hlen_b) = b := by
                have : (c1 ++ [a] ++ c2 ++ [b] ++ c3)[c1.length + 1 + c2.length]'hlen_b = b := by
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                  rw [List.getElem_append_right (by omega)]
                  have hsub : c1.length + 1 + c2.length - c1.length = c2.length + 1 := by omega
                  simp only [hsub, List.getElem_cons_succ]
                  rw [List.getElem_append_right (le_refl _)]; simp
                simpa [heq] using this
              by_cases hca : c1.length < A.length
              · rw [List.getElem_append_left hca] at hget_a
                have hfa := hA a (hget_a ▸ List.getElem_mem hca)
                cases a <;> simp at ha hfa
              · have hcb : A.length ≤ c1.length + 1 + c2.length := by omega
                rw [List.getElem_append_right hcb] at hget_b
                have hfb := hB b (hget_b ▸ List.getElem_mem _)
                cases b <;> simp at hb hfb
            have hA_ent : ∀ x ∈ entryItems.filter (fun it => decide (it.pre = q)),
                match x with | .tail _ _ _ => False | _ => True := by
              intro x hx; have hx' := (List.mem_filter.mp hx).1
              rw [hentry_eq, List.mem_append, hprov_eq] at hx'
              rcases hx' with h | h <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial)
            have hB_tail : ∀ x ∈ tailItems.filter (fun it => decide (it.pre = q)),
                match x with | .tail _ _ _ => True | _ => False := by
              intro x hx; have hx' := (List.mem_filter.mp hx).1
              rw [htail_eq, List.mem_flatMap] at hx'
              obtain ⟨c0, _, hm0⟩ := hx'
              rw [(buildChildTailItems_spec NH fPre c0 0 (outLight c0)).1] at hm0
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm0; trivial
            exact hno_te _ _ hA_ent hB_tail (pass1[v]'hv) (pass1[u]'hu) _ _ _
              (by rw [← List.filter_append]; exact hstab.symm)
              (by rw [hpv]; trivial) (by rcases hpu with h | ⟨_, h⟩ <;> (rw [h]; trivial))
          · rcases hpu with h | ⟨_, h⟩ <;> rw [h] at hpv <;> cases hpv
    -- Also for two tails of child `c` in `pass1`, increasing index in `pass1` ↔ increasing `idx`!
    have htail_order_pass1 : ∀ (u v : ℕ) (hu : u < pass1.length) (hv : v < pass1.length)
        (p1 p2 : Fin D.N) (idx1 idx2 : ℕ),
        pass1[u]'hu = .tail c p1 idx1 → pass1[v]'hv = .tail c p2 idx2 →
        (u < v ↔ idx1 < idx2) := by
      intro u v hu hv p1 p2 idx1 idx2 htu htv
      -- Both tails come from `buildChildTailItems NH fPre c 0 (outLight c)` which is already sorted by `pre` and strictly increasing in `idx`!
      have hmem1 := htail_in_all _ (hpass1_perm.mem_iff.mp (List.getElem_mem hu)) (by rw [htu])
      have hmem2 := htail_in_all _ (hpass1_perm.mem_iff.mp (List.getElem_mem hv)) (by rw [htv])
      rw [(buildChildTailItems_spec NH fPre c 0 (outLight c)).1] at hmem1 hmem2
      obtain ⟨j1, _, hj1⟩ := List.mem_map.mp hmem1
      obtain ⟨j2, _, hj2⟩ := List.mem_map.mp hmem2
      rw [htu] at hj1; rw [htv] at hj2
      cases hj1; cases hj2
      simp only [zero_add]
      have hj1_lt : j1.1 < (outLight c).length := List.mem_range.mp j1.2
      have hj2_lt : j2.1 < (outLight c).length := List.mem_range.mp j2.2
      have hmono := List.pairwise_iff_getElem.mp hpass1_sort
      have hol_mono := List.pairwise_iff_getElem.mp (hol_sort c)
      -- Helper: if `j1.1 < j2.1`, then `u < v`!
      have hfwd : ∀ (a b : ℕ) (ha : a < pass1.length) (hb : b < pass1.length)
          (ja jb : Fin (outLight c).length),
          pass1[a]'ha = .tail c (fPre (D.src ((outLight c)[ja.val]'ja.isLt).e)) ja.val →
          pass1[b]'hb = .tail c (fPre (D.src ((outLight c)[jb.val]'jb.isLt).e)) jb.val →
          ja.val < jb.val → a < b := by
        intro a b ha hb ja jb hta htb hjlt
        have hple : (fPre (D.src ((outLight c)[ja.val]'ja.isLt).e)).val ≤
            (fPre (D.src ((outLight c)[jb.val]'jb.isLt).e)).val :=
          hol_mono ja.val jb.val ja.isLt jb.isLt hjlt
        rcases lt_or_eq_of_le hple with hplt | hpeq
        · by_contra hge; push Not at hge
          rcases lt_or_eq_of_le hge with hba | rfl
          · have := hmono b a hb ha hba
            rw [hta, htb] at this; simp only [SweepItem.pre] at this; omega
          · have heq_t : pass1[b]'hb = pass1[b]'ha := rfl
            rw [heq_t, hta] at htb; injection htb with _ _ hij; omega
        · -- Equal `pre`: by `countingSort_stable`, relative order matches `allItems`, where `tail c _ ja` precedes `tail c _ jb`!
          set q0 := fPre (D.src ((outLight c)[ja.val]'ja.isLt).e)
          have hqb : fPre (D.src ((outLight c)[jb.val]'jb.isLt).e) = q0 := Fin.ext hpeq.symm
          have hstab := countingSort_stable D.N SweepItem.pre allItems q0
          -- Prove by contradiction if `b < a`: then in `allItems.filter (pre = q0)`, `jb` precedes `ja`!
          by_contra hge; push Not at hge
          rcases lt_or_eq_of_le hge with hba | rfl
          · -- In `allItems`, every `.tail c _ idx` appears in strictly increasing `idx` order!
            have hpw_all : (allItems.filter (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)).Pairwise
                (fun x y => match x, y with | .tail _ _ i1, .tail _ _ i2 => i1 < i2 | _, _ => True) := by
              dsimp only [allItems]
              rw [List.filter_append]
              have he_nil : entryItems.filter (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false) = [] := by
                rw [List.filter_eq_nil_iff]; intro x hx
                rw [hentry_eq, List.mem_append, hprov_eq] at hx
                rcases hx with h | h <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp)
              rw [he_nil, List.nil_append, htail_eq, List.filter_flatMap]
              have hflat_eq : ((List.finRange NH.K).flatMap fun c0 =>
                  (buildChildTailItems NH fPre c0 0 (outLight c0)).val.filter
                    (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)) =
                  (buildChildTailItems NH fPre c 0 (outLight c)).val := by
                have hgen : ∀ (cs : List (Fin NH.K)), cs.Nodup → c ∈ cs →
                    (cs.flatMap fun c0 =>
                      (buildChildTailItems NH fPre c0 0 (outLight c0)).val.filter
                        (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)) =
                    (buildChildTailItems NH fPre c 0 (outLight c)).val := by
                  intro cs hnd hc_in
                  induction cs with
                  | nil => cases hc_in
                  | cons c0 rest ihc =>
                    obtain ⟨hc0_not, hrest_nd⟩ := List.nodup_cons.mp hnd
                    rw [List.flatMap_cons]
                    by_cases heq0 : c0 = c
                    · subst c0
                      have h1 : (buildChildTailItems NH fPre c 0 (outLight c)).val.filter
                          (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false) =
                          (buildChildTailItems NH fPre c 0 (outLight c)).val := by
                        rw [List.filter_eq_self]; intro x hx
                        rw [(buildChildTailItems_spec NH fPre c 0 (outLight c)).1] at hx
                        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
                      have h2 : (rest.flatMap fun c1 =>
                          (buildChildTailItems NH fPre c1 0 (outLight c1)).val.filter
                            (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)) = [] := by
                        rw [List.flatMap_eq_nil_iff]; intro c1 hc1
                        rw [List.filter_eq_nil_iff]; intro x hx
                        rw [(buildChildTailItems_spec NH fPre c1 0 (outLight c1)).1] at hx
                        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
                        have hne : c1 ≠ c := fun h => hc0_not (h ▸ hc1)
                        simp [hne]
                      rw [h1, h2, List.append_nil]
                    · have h1 : (buildChildTailItems NH fPre c0 0 (outLight c0)).val.filter
                          (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false) = [] := by
                        rw [List.filter_eq_nil_iff]; intro x hx
                        rw [(buildChildTailItems_spec NH fPre c0 0 (outLight c0)).1] at hx
                        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp [heq0]
                      rw [h1, List.nil_append, ihc hrest_nd ((List.mem_cons.mp hc_in).resolve_left (Ne.symm heq0))]
                exact hgen (List.finRange NH.K) (List.nodup_finRange NH.K) (List.mem_finRange c)
              rw [hflat_eq, (buildChildTailItems_spec NH fPre c 0 (outLight c)).1]
              rw [List.pairwise_iff_getElem]
              intro r1 r2 hr1 hr2 hlt_r
              simp only [List.getElem_map, List.getElem_attach, List.getElem_range, zero_add]
              exact hlt_r
            -- Filter both sides of `hstab` by `(tail of c)`!
            have hpw_filt : ((pass1.filter (fun it => decide (it.pre = q0))).filter
                (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)).Pairwise
                (fun x y => match x, y with | .tail _ _ i1, .tail _ _ i2 => i1 < i2 | _, _ => True) := by
              rw [hstab, List.filter_comm]
              exact hpw_all.filter _
            -- Since `b < a` in `pass1` and both pass both filters, `pass1[b]` precedes `pass1[a]`, giving `jb < ja`!
            obtain ⟨l1, l2, l3, hp1_eq⟩ := hlist_two pass1 b a hb ha hba
            rw [hp1_eq] at hpw_filt
            simp only [List.filter_append, List.filter_cons, List.filter_nil, hta, htb, SweepItem.pre, hqb,
              decide_true, ↓reduceIte] at hpw_filt
            have hsub_list :
                ([SweepItem.tail c q0 jb.val, SweepItem.tail c q0 ja.val] : List (SweepItem NH.K D.M D.N)).Sublist
                  (((l1.filter (fun it => decide (it.pre = q0))).filter
                      (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)) ++
                    [SweepItem.tail c q0 jb.val] ++
                    ((l2.filter (fun it => decide (it.pre = q0))).filter
                      (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)) ++
                    [SweepItem.tail c q0 ja.val] ++
                    ((l3.filter (fun it => decide (it.pre = q0))).filter
                      (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false))) := by
              have hnil := List.nil_sublist (α := SweepItem NH.K D.M D.N)
              have heq_l : ([SweepItem.tail c q0 jb.val, SweepItem.tail c q0 ja.val] : List (SweepItem NH.K D.M D.N)) =
                  ([] : List (SweepItem NH.K D.M D.N)) ++ [SweepItem.tail c q0 jb.val] ++
                  ([] : List (SweepItem NH.K D.M D.N)) ++ [SweepItem.tail c q0 ja.val] ++
                  ([] : List (SweepItem NH.K D.M D.N)) := rfl
              rw [heq_l]
              exact List.Sublist.append
                (List.Sublist.append
                  (List.Sublist.append
                    (List.Sublist.append (hnil _) (List.Sublist.refl _))
                    (hnil _))
                  (List.Sublist.refl _))
                (hnil _)
            have hsub := hpw_filt.sublist hsub_list
            simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hsub
            omega
          · have heq_t : pass1[b]'hb = pass1[b]'ha := rfl
            rw [heq_t, hta] at htb; injection htb with _ _ hij; omega
      constructor
      · intro hlt
        by_contra hge; push Not at hge
        rcases lt_or_eq_of_le hge with hjgt | hjeq
        · have := hfwd v u hv hu ⟨j2.1, hj2_lt⟩ ⟨j1.1, hj1_lt⟩ (by simpa using htv) (by simpa using htu) hjgt; omega
        · have hne : u ≠ v := by omega
          -- Cannot have duplicate `(c, j1.1)` in `allItems`!
          have hcnt1 : allItems.countP (fun it => match it with | .tail c' _ idx => decide (c' = c ∧ idx = j1.1) | _ => false) = 1 := by
            dsimp only [allItems]
            rw [List.countP_append]
            have hc_ent : entryItems.countP (fun it => match it with | .tail c' _ idx => decide (c' = c ∧ idx = j1.1) | _ => false) = 0 := by
              rw [List.countP_eq_zero]; intro x hx
              rw [hentry_eq, List.mem_append, hprov_eq] at hx
              rcases hx with h | h <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp)
            rw [hc_ent, zero_add, htail_eq, List.countP_flatMap]
            have hsum_c : ((List.finRange NH.K).map fun c0 =>
                (buildChildTailItems NH fPre c0 0 (outLight c0)).val.countP
                  (fun it => match it with | .tail c' _ idx => decide (c' = c ∧ idx = j1.1) | _ => false)).sum = 1 := by
              have hval_c : ∀ c0 : Fin NH.K,
                  (buildChildTailItems NH fPre c0 0 (outLight c0)).val.countP
                    (fun it => match it with | .tail c' _ idx => decide (c' = c ∧ idx = j1.1) | _ => false) =
                  if c0 = c then 1 else 0 := by
                intro c0
                rw [(buildChildTailItems_spec NH fPre c0 0 (outLight c0)).1, List.countP_map]
                by_cases hc0 : c0 = c
                · subst c0; simp only [↓reduceIte, Function.comp_def, true_and, zero_add]
                  have hrew : (List.range (outLight c).length).attach.countP
                      (fun j => decide (j.1 = j1.1)) =
                      (List.range (outLight c).length).countP (fun j => decide (j = j1.1)) := by
                    have : (fun j : {x // x ∈ List.range (outLight c).length} => decide (j.1 = j1.1)) =
                        (fun j => decide (j = j1.1)) ∘ Subtype.val := by
                      funext j; simp
                    rw [this, ← List.countP_map, List.map_attach_eq_pmap]; simp
                  rw [hrew, List.countP_eq_length_filter,
                    filter_eq_singleton_of_nodup List.nodup_range (List.mem_range.mpr hj1_lt)]
                  rfl
                · simp only [hc0, ↓reduceIte, Function.comp_def, false_and, decide_false]
                  rw [List.countP_eq_zero]; intro _ _; simp
              have hmap_eq : (List.finRange NH.K).map (fun c0 =>
                  (buildChildTailItems NH fPre c0 0 (outLight c0)).val.countP
                    (fun it => match it with | .tail c' _ idx => decide (c' = c ∧ idx = j1.1) | _ => false)) =
                  (List.finRange NH.K).map (fun c0 => if c0 = c then 1 else 0) :=
                List.map_congr_left (fun c0 _ => hval_c c0)
              rw [hmap_eq]
              have hfin : (List.finRange NH.K).toFinset = Finset.univ := by ext x; simp [List.mem_finRange]
              have hgen : ∀ (ls : List (Fin NH.K)), ls.Nodup → (ls.map fun c0 => if c0 = c then 1 else 0).sum =
                  ∑ c0 ∈ ls.toFinset, (if c0 = c then 1 else 0) := by
                intro ls; induction ls with
                | nil => intro _; simp
                | cons a tl ih =>
                  intro hnd; obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
                  rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                    Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih htl]
              rw [hgen _ (List.nodup_finRange NH.K), hfin]; simp
            exact hsum_c
          have hcnt_p1 : pass1.countP (fun it => match it with | .tail c' _ idx => decide (c' = c ∧ idx = j1.1) | _ => false) = 1 := by
            rw [hpass1_perm.countP_eq]; exact hcnt1
          -- Yet both `u < v` in `pass1` match the predicate, so `countP ≥ 2`, contradiction!
          obtain ⟨l1, l2, l3, hp1_eq⟩ := hlist_two pass1 u v hu hv hlt
          rw [hp1_eq] at hcnt_p1
          simp only [List.countP_append, List.countP_cons, List.countP_nil, htu, htv, zero_add, hjeq,
            and_self, decide_true, ↓reduceIte] at hcnt_p1
          omega
      · intro hjlt
        exact hfwd u v hu hv ⟨j1.1, hj1_lt⟩ ⟨j2.1, hj2_lt⟩ (by simpa using htu) (by simpa using htv) hjlt
    -- Now transfer from `pass1` to `blk = pass1.filter (child = c)` and `revPass`!
    -- Notice: every item of child `c` in `revPass.take i` is strictly BEFORE `revPass[i]` in `blk.reverse`,
    -- hence strictly AFTER `revPass[i]` in `blk` (and thus in `pass1`)!
    have htake_eq : ((revPass.take i).filter (fun it => match it with | .tail c' _ _ => decide (c' = c) | _ => false)) =
        (((revPass.take i).filter (fun it => decide (it.child = c))).filter
          (fun it => match it with | .tail _ _ _ => true | _ => false)) := by
      rw [List.filter_filter]
      congr 1; funext it
      cases it <;> simp only [SweepItem.child, Bool.true_and, Bool.false_and] <;> rfl
    rw [htake_eq]
    set prefC := (revPass.take i).filter (fun it => decide (it.child = c))
    set suffC := (revPass.drop (i + 1)).filter (fun it => decide (it.child = c))
    have hri_child : (revPass[i]'hi).child = c := by
      rcases hent with h | ⟨_, h⟩ <;> simp [h, SweepItem.child]
    have hblk_split : blk.reverse = prefC ++ [revPass[i]'hi] ++ suffC := by
      rw [← hblk_rev]
      have h1 := hlist_one revPass i hi
      conv_lhs => rw [← h1]
      simp only [prefC, suffC, List.filter_append, List.filter_cons, hri_child, decide_true, ↓reduceIte,
        List.append_assoc, List.cons_append, List.nil_append]
    have hblk_split2 : blk = suffC.reverse ++ [revPass[i]'hi] ++ prefC.reverse := by
      have := congrArg List.reverse hblk_split
      simpa [List.reverse_append, List.append_assoc] using this
    -- Every element of `prefC` is in `prefC.reverse`, which appears AFTER `revPass[i]` in `blk` (hence in `pass1`)!
    -- Specifically, `prefC` contains EXACTLY the tails of `c` in `pass1` that satisfy `q.val ≤ p.val`, in DECREASING `idx` order!
    have htails_pref : ∀ (k : ℕ) (hk : k < (outLight c).length),
        let tk := SweepItem.tail c (fPre (D.src ((outLight c)[k]'hk).e)) k
        tk ∈ prefC ↔ q.val ≤ (fPre (D.src ((outLight c)[k]'hk).e)).val := by
      intro k hk tk
      have htk_in_all : tk ∈ allItems := by
        dsimp only [allItems]
        refine List.mem_append.mpr (Or.inr ?_)
        rw [htail_eq, List.mem_flatMap]
        refine ⟨c, List.mem_finRange c, ?_⟩
        rw [(buildChildTailItems_spec NH fPre c 0 (outLight c)).1]
        exact List.mem_map.mpr ⟨⟨k, List.mem_range.mpr hk⟩, List.mem_attach _ _, by simp [tk]⟩
      have htk_in_blk : tk ∈ blk :=
        List.mem_filter.mpr ⟨hpass1_perm.mem_iff.mpr htk_in_all, by simp [tk, SweepItem.child]⟩
      -- Find positions `u, v` of `revPass[i]` and `tk` in `pass1` (preserving order in `blk = pass1.filter (child = c)`!)
      -- Actually prove order directly on `blk`: `blk` is a sublist of `pass1`, so `hpass1_rel` holds on `blk`!
      have hblk_rel : ∀ (u v : ℕ) (hu : u < blk.length) (hv : v < blk.length) (p : Fin D.N) (idx : ℕ),
          (blk[u]'hu = .provEntry c q ∨ ∃ e, blk[u]'hu = .arcEntry c q e) →
          blk[v]'hv = .tail c p idx →
          (u < v ↔ q.val ≤ p.val) := by
        -- Use `List.Sublist` of `blk = pass1.filter ...` in `pass1`!
        have hsub : blk.Sublist pass1 := List.filter_sublist
        intro u v hu hv p idx hbu hbv
        constructor
        · intro hlt
          obtain ⟨u', v', hu', hv', hlt', h1, h2⟩ := hsub_idx hsub u v hu hv hlt
          exact (hpass1_rel u' v' hu' hv' p idx (by rwa [h1]) (by rwa [h2])).mp hlt'
        · intro hle
          by_contra hge; push Not at hge
          rcases lt_or_eq_of_le hge with hvu | rfl
          · obtain ⟨v', u', hv', hu', hlt', h1, h2⟩ := hsub_idx hsub v u hv hu hvu
            have := (hpass1_rel u' v' hu' hv' p idx (by rwa [h2]) (by rwa [h1])).mpr hle
            omega
          · rcases hbu with h | ⟨_, h⟩ <;> rw [h] at hbv <;> cases hbv
      -- Now relate `tk ∈ prefC` to `u < v` in `blk = suffC.reverse ++ [revPass[i]] ++ prefC.reverse`!
      have hpos_ent : suffC.length < blk.length := by rw [hblk_split2]; simp
      have hget_ent : blk[suffC.length]'hpos_ent = revPass[i]'hi := by
        have : (suffC.reverse ++ [revPass[i]'hi] ++ prefC.reverse)[suffC.length]'(by rw [← hblk_split2]; exact hpos_ent) =
            revPass[i]'hi := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append_right (by simp)]; simp
        simpa [hblk_split2] using this
      constructor
      · intro hmem
        have hm_rev : tk ∈ prefC.reverse := List.mem_reverse.mpr hmem
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm_rev
        have hj_lt : j < prefC.length := by simpa using hj
        have hv_lt : suffC.length + 1 + j < blk.length := by rw [hblk_split2]; simp; omega
        have hget_tk : blk[suffC.length + 1 + j]'hv_lt = tk := by
          have : (suffC.reverse ++ [revPass[i]'hi] ++ prefC.reverse)[suffC.length + 1 + j]'(by rw [← hblk_split2]; exact hv_lt) = tk := by
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [List.getElem_append_right (by simp; omega)]
            have hsub : suffC.length + 1 + j - suffC.reverse.length = j + 1 := by simp; omega
            simp only [hsub, List.getElem_cons_succ]
            exact hjeq
          simpa [hblk_split2] using this
        exact (hblk_rel suffC.length (suffC.length + 1 + j) hpos_ent hv_lt _ k
          (by rwa [hget_ent]) hget_tk).mp (by omega)
      · intro hle
        rw [hblk_split2, List.mem_append, List.mem_append] at htk_in_blk
        rcases htk_in_blk with (hs | heq) | hp
        · exfalso
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hs
          have hj_lt : j < suffC.length := by simpa using hj
          have hv_lt : j < blk.length := by rw [hblk_split2]; simp; omega
          have hget_tk : blk[j]'hv_lt = tk := by
            have : (suffC.reverse ++ [revPass[i]'hi] ++ prefC.reverse)[j]'(by rw [← hblk_split2]; exact hv_lt) = tk := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj]; exact hjeq
            simpa [hblk_split2] using this
          have := (hblk_rel suffC.length j hpos_ent hv_lt _ k (by rwa [hget_ent]) hget_tk).mpr hle
          omega
        · rw [List.mem_singleton] at heq
          dsimp only [tk] at heq
          rcases hent with h | ⟨_, h⟩ <;> rw [h] at heq <;> cases heq
        · exact List.mem_reverse.mp hp
    -- Every element of `prefTails := prefC.filter isTail` is a `.tail c _ k` with `k < (outLight c).length`,
    -- and `prefTails` is strictly DECREASING in `k` (since `blk` is strictly INCREASING in `k`!)!
    set prefTails := prefC.filter (fun it => match it with | .tail _ _ _ => true | _ => false)
    have hprefTails_dec : prefTails.Pairwise (fun x y =>
        match x, y with | .tail _ _ i1, .tail _ _ i2 => i2 < i1 | _, _ => True) := by
      have hblk_inc : (blk.filter (fun it => match it with | .tail _ _ _ => true | _ => false)).Pairwise
          (fun x y => match x, y with | .tail _ _ i1, .tail _ _ i2 => i1 < i2 | _, _ => True) := by
        have hsub : (blk.filter (fun it => match it with | .tail _ _ _ => true | _ => false)).Sublist pass1 :=
          List.filter_sublist.trans List.filter_sublist
        rw [List.pairwise_iff_getElem]
        intro u v hu hv hlt
        obtain ⟨u', v', hu', hv', hlt', h1, h2⟩ := hsub_idx hsub u v hu hv hlt
        have hmu := List.mem_filter.mp (List.getElem_mem hu)
        have hmv := List.mem_filter.mp (List.getElem_mem hv)
        have hcu := of_decide_eq_true (List.mem_filter.mp hmu.1).2
        have hcv := of_decide_eq_true (List.mem_filter.mp hmv.1).2
        cases hxu : (blk.filter _)[u]'hu with
        | provEntry _ _ => rw [hxu] at hmu; simp at hmu
        | arcEntry _ _ _ => rw [hxu] at hmu; simp at hmu
        | tail cu pu iu =>
          cases hxv : (blk.filter _)[v]'hv with
          | provEntry _ _ => rw [hxv] at hmv; simp at hmv
          | arcEntry _ _ _ => rw [hxv] at hmv; simp at hmv
          | tail cv pv iv =>
            rw [hxu] at hcu h1; rw [hxv] at hcv h2
            simp only [SweepItem.child] at hcu hcv; subst hcu; subst hcv
            exact (htail_order_pass1 u' v' hu' hv' pu pv iu iv h1 h2).mp hlt'
      have hrev_dec : (blk.reverse.filter (fun it => match it with | .tail _ _ _ => true | _ => false)).Pairwise
          (fun x y => match x, y with | .tail _ _ i1, .tail _ _ i2 => i2 < i1 | _, _ => True) := by
        rw [List.filter_reverse]
        exact (List.pairwise_reverse.mpr hblk_inc).imp (fun {x y} h => by cases x <;> cases y <;> exact h)
      have hsub_pref : prefTails.Sublist (blk.reverse.filter (fun it => match it with | .tail _ _ _ => true | _ => false)) := by
        rw [hblk_split]; simp only [List.filter_append]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
      exact hrev_dec.sublist hsub_pref
    -- Now match `prefTails.getLast?` against `cyclicStartSpec NH fPre (outLight c) q.val`!
    unfold cyclicStartSpec
    cases hfind : (outLight c).findIdx? (fun a => decide (q.val ≤ (fPre (D.src a.e)).val)) with
    | none =>
      have hnil : prefTails = [] := by
        by_contra hne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil prefTails hne
        have hxf := List.mem_filter.mp hx
        have hx_blk : x ∈ blk := List.mem_reverse.mp (by rw [hblk_split]; simp [hxf.1])
        have hx_p1 := List.mem_filter.mp hx_blk
        have hx_c := of_decide_eq_true hx_p1.2
        cases x with
        | provEntry _ _ => simp at hxf
        | arcEntry _ _ _ => simp at hxf
        | tail c' p' k' =>
          simp only [SweepItem.child] at hx_c; subst c'
          have hm := htail_in_all _ (hpass1_perm.mem_iff.mp hx_p1.1) rfl
          rw [(buildChildTailItems_spec NH fPre c 0 (outLight c)).1] at hm
          obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
          cases hj
          have hle := (htails_pref j.1 (List.mem_range.mp j.2)).mp (by simpa using hxf.1)
          have hno := List.findIdx?_eq_none_iff.mp hfind _ (List.getElem_mem (List.mem_range.mp j.2))
          simp only [decide_eq_false_iff_not] at hno
          exact hno hle
      rw [hnil]; rfl
    | some k0 =>
      have ⟨hk0_lt, hk0_sat, hk0_prev⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      have hk0_le : q.val ≤ (fPre (D.src ((outLight c)[k0]'hk0_lt).e)).val := of_decide_eq_true hk0_sat
      set tk0 := SweepItem.tail c (fPre (D.src ((outLight c)[k0]'hk0_lt).e)) k0
      have htk0_mem : tk0 ∈ prefTails :=
        List.mem_filter.mpr ⟨(htails_pref k0 hk0_lt).mpr hk0_le, rfl⟩
      have hne : prefTails ≠ [] := List.ne_nil_of_mem htk0_mem
      have hgl_eq : prefTails.getLast? = some (prefTails.getLast hne) := List.getLast?_eq_getLast_of_ne_nil hne
      rw [hgl_eq]
      have hgl_mem : prefTails.getLast hne ∈ prefTails := List.getLast_mem hne
      have hgl_f := List.mem_filter.mp hgl_mem
      have hgl_blk : prefTails.getLast hne ∈ blk := List.mem_reverse.mp (by rw [hblk_split]; simp [hgl_f.1])
      have hgl_p1 := List.mem_filter.mp hgl_blk
      have hgl_c := of_decide_eq_true hgl_p1.2
      cases hlast : prefTails.getLast hne with
      | provEntry _ _ => rw [hlast] at hgl_f; simp at hgl_f
      | arcEntry _ _ _ => rw [hlast] at hgl_f; simp at hgl_f
      | tail c' p' k' =>
        rw [hlast] at hgl_c hgl_f hgl_p1
        simp only [SweepItem.child] at hgl_c; subst c'
        -- Show `k' = k0`: `k0 ≤ k'` (since `k'` satisfies `q ≤ pre`), and `k' ≤ k0` (since `prefTails` is decreasing and `k'` is last)!
        have hm := htail_in_all _ (hpass1_perm.mem_iff.mp hgl_p1.1) rfl
        rw [(buildChildTailItems_spec NH fPre c 0 (outLight c)).1] at hm
        obtain ⟨j', _, hj'⟩ := List.mem_map.mp hm
        cases hj'; simp only [zero_add]
        have hj'_lt : j'.1 < (outLight c).length := List.mem_range.mp j'.2
        have hj'_le := (htails_pref j'.1 hj'_lt).mp (by simpa using hgl_f.1)
        have hk0_le_j' : k0 ≤ j'.1 := by
          by_contra hlt; push Not at hlt
          have hno := hk0_prev j'.1 hlt
          simp [hj'_le] at hno
        have hj'_le_k0 : j'.1 ≤ k0 := by
          obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ := List.mem_iff_getElem.mp htk0_mem
          have hlast_idx : prefTails.length - 1 < prefTails.length := by
            have := List.length_pos_of_ne_nil hne; omega
          have hget_last : prefTails[prefTails.length - 1]'hlast_idx =
              SweepItem.tail c (fPre (D.src ((outLight c)[j'.1]'hj'_lt).e)) j'.1 := by
            rw [← List.getLast_eq_getElem hne]; simpa only [zero_add] using hlast
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx0_lt) with hlt_i | heq_i
          · have hdec := List.pairwise_iff_getElem.mp hprefTails_dec idx0 (prefTails.length - 1) hidx0_lt hlast_idx hlt_i
            rw [hidx0_eq, hget_last] at hdec; exact le_of_lt hdec
          · have hsame : prefTails[idx0]'hidx0_lt = prefTails[prefTails.length - 1]'hlast_idx := by congr 1
            rw [hsame, hget_last] at hidx0_eq
            dsimp only [tk0] at hidx0_eq
            injection hidx0_eq with _ _ hjk
            exact le_of_eq hjk
        omega
  -- Now extract uniqueness of `provEntry c _` and `arcEntry _ _ e` in `revPass`!
  have hrev_perm_all : revPass.Perm allItems := by
    rw [hrev_eq]
    exact (List.reverse_perm pass2).trans (hpass2_perm.trans hpass1_perm)
  have hprov_cnt : ∀ c : Fin NH.K,
      revPass.countP (fun it => match it with | .provEntry c' _ => decide (c' = c) | _ => false) = 1 := by
    intro c
    rw [hrev_perm_all.countP_eq]
    dsimp only [allItems]; rw [List.countP_append, hentry_eq, List.countP_append, hprov_eq]
    have h1 : (lightArcs.reverse.map fun a => SweepItem.arcEntry a.c2 (fPre (D.dst a.e)) a.e).countP
        (fun it => match it with | .provEntry c' _ => decide (c' = c) | _ => false) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
    have h2 : tailItems.countP (fun it => match it with | .provEntry c' _ => decide (c' = c) | _ => false) = 0 := by
      rw [List.countP_eq_zero]; intro x hx
      rw [htail_eq, List.mem_flatMap] at hx
      obtain ⟨c0, _, hm0⟩ := hx
      rw [(buildChildTailItems_spec NH fPre c0 0 (outLight c0)).1] at hm0
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm0; simp
    rw [h1, h2, zero_add, add_zero, List.countP_map, List.countP_reverse]
    have h3 : (List.finRange NH.K).countP (fun c' => decide (c' = c)) = 1 := by
      rw [List.countP_eq_length_filter,
        filter_eq_singleton_of_nodup (List.nodup_finRange NH.K) (List.mem_finRange c)]
      rfl
    exact h3
  have harc_cnt : ∀ a ∈ lightArcs,
      revPass.countP (fun it => match it with | .arcEntry _ _ e' => decide (e' = a.e) | _ => false) = 1 := by
    intro a ha
    rw [hrev_perm_all.countP_eq]
    dsimp only [allItems]; rw [List.countP_append, hentry_eq, List.countP_append, hprov_eq]
    have h1 : ((List.finRange NH.K).reverse.map fun c => SweepItem.provEntry c (fPre (provRep c))).countP
        (fun it => match it with | .arcEntry _ _ e' => decide (e' = a.e) | _ => false) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp
    have h2 : tailItems.countP (fun it => match it with | .arcEntry _ _ e' => decide (e' = a.e) | _ => false) = 0 := by
      rw [List.countP_eq_zero]; intro x hx
      rw [htail_eq, List.mem_flatMap] at hx
      obtain ⟨c0, _, hm0⟩ := hx
      rw [(buildChildTailItems_spec NH fPre c0 0 (outLight c0)).1] at hm0
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm0; simp
    rw [h1, h2, add_zero, add_zero, List.countP_map, List.countP_reverse]
    have h3 : lightArcs.countP (fun r => decide (r.e = a.e)) = 1 := by
      have : lightArcs.countP (fun r => decide (r.e = a.e)) = (lightArcs.map (·.e)).countP (fun e' => decide (e' = a.e)) := by
        rw [List.countP_map]; rfl
      rw [this, List.countP_eq_length_filter,
        filter_eq_singleton_of_nodup harc_nd (List.mem_map.mpr ⟨a, ha, rfl⟩)]
      rfl
    exact h3
  -- Assemble the spec!
  have hlist_two_rev : ∀ (L : List (SweepItem NH.K D.M D.N)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a < b → ∃ l1 l2 l3, L = l1 ++ [L[a]'ha] ++ l2 ++ [L[b]'hb] ++ l3 := by
    intro L a b ha hb hlt
    have h1 : L.take a ++ L[a]'ha :: L.drop (a + 1) = L := by rw [← List.drop_eq_getElem_cons ha, List.take_append_drop]
    have hb' : b - a - 1 < (L.drop (a + 1)).length := by rw [List.length_drop]; omega
    have h2 : (L.drop (a + 1)).take (b - a - 1) ++ (L.drop (a + 1))[b - a - 1]'hb' :: (L.drop (a + 1)).drop (b - a - 1 + 1) =
        L.drop (a + 1) := by rw [← List.drop_eq_getElem_cons hb', List.take_append_drop]
    have hgb : (L.drop (a + 1))[b - a - 1]'hb' = L[b]'hb := by rw [List.getElem_drop]; congr 1; omega
    have hdb : (L.drop (a + 1)).drop (b - a - 1 + 1) = L.drop (b + 1) := by rw [List.drop_drop]; congr 1; omega
    refine ⟨L.take a, (L.drop (a + 1)).take (b - a - 1), L.drop (b + 1), ?_⟩
    rw [hgb, hdb] at h2; conv_lhs => rw [← h1, ← h2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hsw := hsweep_fold revPass ((none, 0), (fun _ => 0, fun _ => 0)) hrev_sort_child (fun _ h => by cases h)
  unfold computeCyclicStarts
  simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost]
  refine ⟨fun c => ?_, fun a ha => ?_, ?_⟩
  · change (Comp.foldlM sweepStep ((none, 0), (fun _ => 0, fun _ => 0)) revPass).val.2.1 c = _
    have hm : SweepItem.provEntry c (fPre (provRep c)) ∈ revPass := by
      rw [hrev_perm_all.mem_iff]; dsimp only [allItems]
      refine List.mem_append.mpr (Or.inl ?_)
      rw [hentry_eq, List.mem_append, hprov_eq]
      exact Or.inr (List.mem_map.mpr ⟨c, List.mem_reverse.mpr (List.mem_finRange c), rfl⟩)
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
    have huniq : ∀ j (hj : j < revPass.length), i < j → ∀ q', revPass[j]'hj ≠ .provEntry c q' := by
      intro j hj hlt q' hgj
      have hcnt := hprov_cnt c
      obtain ⟨l1, l2, l3, hreq⟩ := hlist_two_rev revPass i j hi hj hlt
      rw [hreq] at hcnt
      simp only [List.countP_append, List.countP_cons, List.countP_nil, hget, hgj,
        decide_true, ↓reduceIte] at hcnt
      omega
    have hr := hsw.1 i hi c (fPre (provRep c)) hget huniq
    simpa using hr.trans (hrev_tail_match i hi c (fPre (provRep c)) (Or.inl hget))
  · change (Comp.foldlM sweepStep ((none, 0), (fun _ => 0, fun _ => 0)) revPass).val.2.2 a.e = _
    have hm : SweepItem.arcEntry a.c2 (fPre (D.dst a.e)) a.e ∈ revPass := by
      rw [hrev_perm_all.mem_iff]; dsimp only [allItems]
      refine List.mem_append.mpr (Or.inl ?_)
      rw [hentry_eq, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨a, List.mem_reverse.mpr ha, rfl⟩)
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
    have huniq : ∀ j (hj : j < revPass.length), i < j → ∀ c' q', revPass[j]'hj ≠ .arcEntry c' q' a.e := by
      intro j hj hlt c' q' hgj
      have hcnt := harc_cnt a ha
      obtain ⟨l1, l2, l3, hreq⟩ := hlist_two_rev revPass i j hi hj hlt
      rw [hreq] at hcnt
      simp only [List.countP_append, List.countP_cons, List.countP_nil, hget, hgj,
        decide_true, ↓reduceIte] at hcnt
      omega
    have hr := hsw.2.1 i hi a.c2 (fPre (D.dst a.e)) a.e hget huniq
    simpa using hr.trans (hrev_tail_match i hi a.c2 (fPre (D.dst a.e)) (Or.inr ⟨a.e, hget⟩))
  · -- Total cost bound: `≤ 60 * NH.K + 85 * lightArcs.length + 10 * D.N + 4`
    change (Comp.foldlM (fun acc c => Comp.emit .arrayWrite (SweepItem.provEntry c (fPre (provRep c)) :: acc))
        [] (List.finRange NH.K)).cost +
      ((Comp.foldlM (fun acc a => Comp.emit .arrayWrite (SweepItem.arcEntry a.c2 (fPre (D.dst a.e)) a.e :: acc))
        provItems lightArcs).cost +
      ((Comp.foldlM (fun acc c => Comp.bind (buildChildTailItems NH fPre c 0 (outLight c)) fun ts => Comp.pure (acc ++ ts))
        [] (List.finRange NH.K)).cost +
      ((countingSort D.N SweepItem.pre allItems).cost +
      ((countingSort NH.K SweepItem.child pass1).cost +
      ((reverseComp pass2).cost +
      ((Comp.foldlM sweepStep ((none, 0), (fun _ => 0, fun _ => 0)) revPass).cost + 0)))))) ≤ _
    have c1 := (hprov_build (List.finRange NH.K) []).2
    rw [List.length_finRange] at c1
    have c2 := (harc_build lightArcs provItems).2
    have c3 := (htail_build (List.finRange NH.K) []).2
    rw [hsum_list, List.length_finRange] at c3
    have c4 := countingSort_cost_le D.N SweepItem.pre allItems
    have c5 := countingSort_cost_le NH.K SweepItem.child pass1
    rw [hpass1_perm.length_eq] at c5
    have c6 : (reverseComp pass2).cost = allItems.length := by
      simp [reverseComp, hpass2_perm.length_eq, hpass1_perm.length_eq]
    have c7 : (Comp.foldlM sweepStep ((none, 0), (fun _ => 0, fun _ => 0)) revPass).cost ≤
        7 * revPass.length + 1 :=
      Comp.foldlM_cost_le sweepStep 2 (fun st it => by cases it <;> simp [sweepStep]) _ _
    have hrev_len : revPass.length = allItems.length := by
      simp [hrev_eq, hpass2_perm.length_eq, hpass1_perm.length_eq]
    omega

/-! ## Section 4: Preorder-Guided DFS, Tour Length Bound (Lemma 4.4), and Gap Sum (Lemma 4.5) -/

/-- Build an `O(1)`-lookup table `ℕ → Option α` for a list `xs` in `xs.length` ops. -/
private def buildListTable {α : Type} (idx : ℕ) (tbl : ℕ → Option α) :
    List α → Comp (ℕ → Option α)
  | [] => Comp.pure tbl
  | a :: rest =>
    Comp.bind (Comp.emit .arrayWrite (Function.update tbl idx (some a))) fun tbl' =>
      buildListTable (idx + 1) tbl' rest

private theorem buildListTable_spec {α : Type} (idx : ℕ) (tbl : ℕ → Option α) (xs : List α) :
    (∀ (j : ℕ) (hj : j < xs.length), (buildListTable idx tbl xs).val (idx + j) = some (xs[j]'hj)) ∧
    (∀ i, i < idx → (buildListTable idx tbl xs).val i = tbl i) ∧
    (buildListTable idx tbl xs).cost = xs.length := by
  induction xs generalizing idx tbl with
  | nil => simp [buildListTable]
  | cons a rest ih =>
    have hrec := ih (idx + 1) (Function.update tbl idx (some a))
    simp only [buildListTable, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
      List.length_cons]
    refine ⟨?_, ?_, by omega⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, add_zero]
        rw [hrec.2.1 idx (by omega), Function.update_self]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have h := hrec.1 j' (by omega)
        have heq : idx + 1 + j' = idx + (j' + 1) := by omega
        rwa [heq] at h
    · intro i hi
      rw [hrec.2.1 i (by omega), Function.update_of_ne (by omega)]

/-- Build `outArr c : ℕ → Option (LightArcRec NH.K D.M)` and `outLen c : ℕ` for all `c : Fin NH.K`
in `O(K + M)` ops. -/
private def buildOutArrays {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (outLight : Fin NH.K → List (LightArcRec NH.K D.M)) :
    Comp ((Fin NH.K → ℕ → Option (LightArcRec NH.K D.M)) × (Fin NH.K → ℕ)) :=
  Comp.foldlM
    (fun (st : (Fin NH.K → ℕ → Option (LightArcRec NH.K D.M)) × (Fin NH.K → ℕ)) (c : Fin NH.K) =>
      Comp.bind (buildListTable 0 (fun _ => none) (outLight c)) fun tbl =>
        Comp.emitN .arrayWrite 2 (Function.update st.1 c tbl, Function.update st.2 c (outLight c).length))
    (fun _ _ => none, fun _ => 0)
    (List.finRange NH.K)

private theorem buildOutArrays_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (outLight : Fin NH.K → List (LightArcRec NH.K D.M)) :
    let res := (buildOutArrays NH outLight).val
    (∀ (c : Fin NH.K) (j : ℕ) (hj : j < (outLight c).length), res.1 c j = some ((outLight c)[j]'hj)) ∧
    (∀ c : Fin NH.K, res.2 c = (outLight c).length) ∧
    (buildOutArrays NH outLight).cost = 7 * NH.K + (∑ c : Fin NH.K, (outLight c).length) + 1 := by
  let step := fun (st : (Fin NH.K → ℕ → Option (LightArcRec NH.K D.M)) × (Fin NH.K → ℕ)) (c : Fin NH.K) =>
    Comp.bind (buildListTable 0 (fun _ => none) (outLight c)) fun tbl =>
      Comp.emitN .arrayWrite 2 (Function.update st.1 c tbl, Function.update st.2 c (outLight c).length)
  have hgen : ∀ (cs : List (Fin NH.K)) st, cs.Nodup →
      let r := (Comp.foldlM step st cs).val
      (∀ c ∈ cs, (∀ j (hj : j < (outLight c).length), r.1 c j = some ((outLight c)[j]'hj)) ∧
        r.2 c = (outLight c).length) ∧
      (∀ c ∉ cs, r.1 c = st.1 c ∧ r.2 c = st.2 c) ∧
      (Comp.foldlM step st cs).cost = (cs.map fun c => (outLight c).length + 2).sum + 5 * cs.length + 1 := by
    intro cs
    induction cs with
    | nil => intro st _; simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]
    | cons x rest ih =>
      intro st hnd
      obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hb := buildListTable_spec 0 (fun _ => none) (outLight x)
      have hrec := ih (step st x).val hrest_nd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons, List.length_cons]
      have hsc : (step st x).cost = (outLight x).length + 2 := by
        simp only [step, Comp.bind_cost', Comp.emitN_cost, hb.2.2]
      refine ⟨?_, ?_, by omega⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hr
        · have h1 := hrec.2.1 c hx_not
          rw [h1.1, h1.2]
          simp only [step, Comp.bind_val', Comp.emitN_val, Function.update_self]
          exact ⟨fun j hj => by simpa using hb.1 j hj, trivial⟩
        · exact hrec.1 c hr
      · intro c hc
        have hcx : c ≠ x := fun h => hc (h ▸ List.mem_cons_self ..)
        have hcr : c ∉ rest := fun h => hc (List.mem_cons_of_mem _ h)
        have h1 := hrec.2.1 c hcr
        rw [h1.1, h1.2]
        simp only [step, Comp.bind_val', Comp.emitN_val, Function.update_of_ne hcx]
        exact ⟨trivial, trivial⟩
  have hall := hgen (List.finRange NH.K) (fun _ _ => none, fun _ => 0) (List.nodup_finRange NH.K)
  refine ⟨fun c => (hall.1 c (List.mem_finRange c)).1, fun c => (hall.1 c (List.mem_finRange c)).2, ?_⟩
  change (Comp.foldlM step _ (List.finRange NH.K)).cost = _
  rw [hall.2.2]
  have hsum : ((List.finRange NH.K).map fun c => (outLight c).length + 2).sum =
      ∑ c : Fin NH.K, ((outLight c).length + 2) := by
    have hfin : (List.finRange NH.K).toFinset = Finset.univ := by ext x; simp [List.mem_finRange]
    rw [← hfin]
    have h1 : ∀ (ls : List (Fin NH.K)), ls.Nodup → (ls.map fun c => (outLight c).length + 2).sum =
        ∑ c ∈ ls.toFinset, ((outLight c).length + 2) := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnd; obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih htl]
    exact h1 (List.finRange NH.K) (List.nodup_finRange NH.K)
  rw [hsum, List.length_finRange, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Mutable state for preorder-guided DFS across an internal node `X`. -/
private structure DFSState (K N : ℕ) where
  visited : Fin K → Bool
  finished : List (Fin K)
  rep : Fin K → Fin N
  mark : Fin K → ℝ
  tourLen : ℝ
  curPos : Option (Fin N)

/-- Preorder-guided DFS recursion on a child `c` entered at state `xc` with cyclic start `startIdx`. -/
private noncomputable def dfsChild {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fIdx : TreeQueryIndex NH.F) (fRootDist : Fin D.N → ℝ)
    (outArr : Fin NH.K → ℕ → Option (LightArcRec NH.K D.M))
    (outLen : Fin NH.K → ℕ) (arcStart : Fin D.M → ℕ) :
    ℕ → Fin NH.K → Fin D.N → ℕ → DFSState NH.K D.N → Comp (DFSState NH.K D.N)
  | 0, _, _, _, st => Comp.pure st
  | rem + 1, c, xc, startIdx, st =>
    -- Mark `c` visited and set `rep c := xc`, local position `pos := xc`.
    Comp.bind
      (Comp.emitN .arrayWrite 2
        { st with
          visited := Function.update st.visited c true
          rep := Function.update st.rep c xc
          curPos := some xc }) fun st0 =>
    let deg := outLen c
    let rec scanLoop : ℕ → ℕ → Fin D.N → DFSState NH.K D.N → Comp (Fin D.N × DFSState NH.K D.N)
      | 0, _, pos, s => Comp.pure (pos, s)
      | left + 1, step, pos, s =>
        let idx := if deg = 0 then 0 else (startIdx + step) % deg
        Comp.bind (Comp.emit .arrayRead (outArr c idx)) fun oa =>
          match oa with
          | none => scanLoop left (step + 1) pos s
          | some a =>
            Comp.bind (Comp.emit .arrayRead (s.visited a.c2)) fun vis =>
              if vis then
                scanLoop left (step + 1) pos s
              else
                -- Move inside `F[c]` from `pos` to `D.src a.e`, traverse `a.e` forward,
                -- recurse on `a.c2` at `D.dst a.e`, traverse `a.e` backward, set `pos := D.src a.e`.
                Comp.bind (fDistComp fIdx fRootDist pos (D.src a.e)) fun fd =>
                Comp.bind (Comp.realAdd s.tourLen fd) fun t1 =>
                Comp.bind (Comp.realAdd t1 (D.len a.e)) fun t2 =>
                Comp.bind (Comp.emit .arrayRead (arcStart a.e)) fun st2 =>
                Comp.bind
                  (dfsChild NH fIdx fRootDist outArr outLen arcStart rem a.c2 (D.dst a.e) st2
                    { s with tourLen := t2, curPos := some (D.dst a.e) }) fun sAfter =>
                Comp.bind (Comp.realAdd sAfter.tourLen (D.len a.e)) fun t3 =>
                  scanLoop left (step + 1) (D.src a.e)
                    { sAfter with tourLen := t3, curPos := some (D.src a.e) }
    Comp.bind (scanLoop deg 0 xc st0) fun ⟨posEnd, st1⟩ =>
    -- Return inside `F[c]` from `posEnd` back to `xc`, record `mark c := tEnd`, prepend `c` to `finished`.
    Comp.bind (fDistComp fIdx fRootDist posEnd xc) fun fdBack =>
    Comp.bind (Comp.realAdd st1.tourLen fdBack) fun tEnd =>
      Comp.emitN .arrayWrite 2
        { st1 with
          tourLen := tEnd
          curPos := some xc
          mark := Function.update st1.mark c tEnd
          finished := c :: st1.finished }

/-- Outer DFS loop over `sortedCh X` for a single internal node `X`. -/
private noncomputable def dfsRootsLoop {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fIdx : TreeQueryIndex NH.F) (fRootDist : Fin D.N → ℝ)
    (outArr : Fin NH.K → ℕ → Option (LightArcRec NH.K D.M))
    (outLen : Fin NH.K → ℕ) (provRep : Fin NH.K → Fin D.N)
    (provStart : Fin NH.K → ℕ) (arcStart : Fin D.M → ℕ)
    (fuel : ℕ) : List (Fin NH.K) → Option (Fin D.N) → DFSState NH.K D.N → Comp (DFSState NH.K D.N)
  | [], _, st => Comp.pure st
  | c :: rest, prevRoot, st =>
    Comp.bind (Comp.emit .arrayRead (st.visited c)) fun vis =>
      if vis then
        dfsRootsLoop NH fIdx fRootDist outArr outLen provRep provStart arcStart fuel rest prevRoot st
      else
        Comp.bind (Comp.emit .arrayRead (provRep c)) fun rc =>
        Comp.bind (Comp.emit .arrayRead (provStart c)) fun sc =>
        Comp.bind
          (match prevRoot with
           | none => Comp.pure st.tourLen
           | some rp =>
             Comp.bind (fDistComp fIdx fRootDist rp rc) fun fd =>
               Comp.realAdd st.tourLen fd) fun tStart =>
        Comp.bind
          (dfsChild NH fIdx fRootDist outArr outLen arcStart fuel c rc sc
            { st with tourLen := tStart, curPos := some rc }) fun st' =>
          dfsRootsLoop NH fIdx fRootDist outArr outLen provRep provStart arcStart fuel rest (some rc) st'

/-- Compute adjacent gap certificates `gap X t = mark c1 - mark c2` via `SignedReal` in `O(d)` ops. -/
private noncomputable def computeNodeGaps {K : ℕ} (mark : Fin K → ℝ) :
    ℕ → List (Fin K) → (ℕ → ℝ) → Comp (ℕ → ℝ)
  | _, [], g => Comp.pure g
  | _, [_], g => Comp.pure g
  | t, c1 :: c2 :: rest, g =>
    Comp.bind (Comp.signedAdd (mark c1, mark c2) (0, 0)) fun diff =>
    Comp.bind (Comp.emit .arrayWrite (Function.update g t diff.val)) fun g' =>
      computeNodeGaps mark (t + 1) (c2 :: rest) g'

private theorem computeNodeGaps_spec {K : ℕ} (mark : Fin K → ℝ) :
    ∀ (t : ℕ) (ord : List (Fin K)) (g : ℕ → ℝ),
      (∀ (j : ℕ) (hj : j + 1 < ord.length),
        (computeNodeGaps mark t ord g).val (t + j) = mark (ord[j]'(by omega)) - mark (ord[j + 1]'hj)) ∧
      (∀ i < t, (computeNodeGaps mark t ord g).val i = g i) ∧
      (computeNodeGaps mark t ord g).cost ≤ 3 * ord.length := by
  intro t ord
  induction ord generalizing t with
  | nil => intro g; simp [computeNodeGaps]
  | cons c1 rest ih =>
    cases rest with
    | nil => intro g; simp [computeNodeGaps]
    | cons c2 tl =>
      intro g
      have hrec := ih (t + 1) (Function.update g t (mark c1 - mark c2))
      have hdiff : (Comp.signedAdd (mark c1, mark c2) (0, 0)).val.val = mark c1 - mark c2 := by
        rw [Comp.signedAdd_val]; simp [Comp.SignedReal.val]
      have hcost := hrec.2.2
      simp only [List.length_cons] at hcost
      simp only [computeNodeGaps, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost,
        Comp.signedAdd_cost, hdiff, List.length_cons]
      refine ⟨?_, ?_, by omega⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [hrec.2.1 t (by omega), Function.update_self]
        | succ j' =>
          have h := hrec.1 j' (by simp at hj ⊢; omega)
          have heq : t + 1 + j' = t + (j' + 1) := by omega
          rw [heq] at h; simpa using h
      · intro i hi
        rw [hrec.2.1 i (by omega), Function.update_of_ne (by omega)]

/-- Run preorder-guided DFS and gap extraction on ALL internal nodes `X` in `O(M + N)` ops. -/
private noncomputable def runAllChildDFS {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fIdx : TreeQueryIndex NH.F) (fRootDist : Fin D.N → ℝ)
    (sortedCh : Fin NH.K → List (Fin NH.K))
    (provRep : Fin NH.K → Fin D.N)
    (outArr : Fin NH.K → ℕ → Option (LightArcRec NH.K D.M))
    (outLen : Fin NH.K → ℕ)
    (provStart : Fin NH.K → ℕ) (arcStart : Fin D.M → ℕ) :
    Comp ((Fin NH.K → List (Fin NH.K)) × (Fin NH.K → Fin D.N) × (Fin NH.K → ℕ → ℝ)) :=
  Comp.bind
    (Comp.foldlM
      (fun (acc : (Fin NH.K → Bool) × (Fin NH.K → Fin D.N) × (Fin NH.K → ℝ) ×
                  (Fin NH.K → List (Fin NH.K)) × (Fin NH.K → ℕ → ℝ))
           (X : Fin NH.K) =>
        if NH.isInternal X then
          let st0 : DFSState NH.K D.N :=
            { visited := acc.1
              finished := []
              rep := acc.2.1
              mark := acc.2.2.1
              tourLen := 0
              curPos := none }
          Comp.bind
            (dfsRootsLoop NH fIdx fRootDist outArr outLen provRep provStart arcStart
              (sortedCh X).length (sortedCh X) none st0) fun stF =>
          Comp.bind (computeNodeGaps stF.mark 0 stF.finished (fun _ => 0)) fun gX =>
            Comp.emitN .arrayWrite 2
              (stF.visited, stF.rep, stF.mark,
               Function.update acc.2.2.2.1 X stF.finished,
               Function.update acc.2.2.2.2 X gX)
        else Comp.emit .arrayRead acc)
      (fun _ => false, provRep, fun _ => 0, fun _ => [], fun _ _ => 0)
      (List.finRange NH.K)) fun res =>
  Comp.pure (res.2.2.2.1, res.2.1, res.2.2.2.2)

/-! ### Core Invariant and Proof of Lemma 4.4 (`lem:tour`) & Lemma 4.5 (`lem:gaps`) -/

/-- Set of visited children of `X` in `st`. -/
private def visChildren {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (X : Fin NH.K) (st : DFSState NH.K D.N) : Finset (Fin NH.K) :=
  Finset.univ.filter fun u : Fin NH.K => NH.forest.parent u = some X ∧ st.visited u = true

/-- Set of unvisited children of `X` in `st`. -/
private def unvisChildren {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (X : Fin NH.K) (st : DFSState NH.K D.N) : Finset (Fin NH.K) :=
  Finset.univ.filter fun u : Fin NH.K => NH.forest.parent u = some X ∧ st.visited u = false

/-- Invariant maintained throughout DFS on a single internal node `X`. -/
private structure DFSInv {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (X : Fin NH.K)
    (outLight : Fin NH.K → List (LightArcRec NH.K D.M))
    (st : DFSState NH.K D.N) (rankBound : Option ℕ) : Prop where
  fin_nodup : st.finished.Nodup
  fin_child : ∀ u ∈ st.finished, NH.forest.parent u = some X ∧ st.visited u = true
  vis_rank_or_fin : ∀ u : Fin NH.K, NH.forest.parent u = some X → st.visited u = true →
    u ∉ st.finished → match rankBound with | none => False | some rb => NH.childRank X u < rb
  rep_below : ∀ u : Fin NH.K, NH.forest.parent u = some X → st.visited u = true →
    NH.forest.IsAncestor u (NH.leaf (st.rep u))
  mark_bounds : ∀ u ∈ st.finished, 0 ≤ st.mark u ∧ st.mark u ≤ st.tourLen
  tourLen_nonneg : 0 ≤ st.tourLen
  cur_dist : ∀ p, st.curPos = some p → ∀ u ∈ st.finished,
    phys.dist (D.proj (st.rep u)) (D.proj p) ≤ ((st.tourLen - st.mark u : ℝ) : WithTop ℝ)
  adj_gaps : ∀ (t : ℕ) (ht : t + 1 < st.finished.length),
    let c1 := st.finished[t]'(by omega)
    let c2 := st.finished[t + 1]'ht
    st.mark c2 ≤ st.mark c1 ∧
    phys.dist (D.proj (st.rep c1)) (D.proj (st.rep c2)) ≤ ((st.mark c1 - st.mark c2 : ℝ) : WithTop ℝ)
  topo_fin : ∀ u ∈ st.finished, ∀ a ∈ outLight u,
    a.c2 ∈ st.finished ∧ st.finished.idxOf u < st.finished.idxOf a.c2

/-- Advancing `curPos` from `p` to `q` with certified physical distance `≤ δ` (`0 ≤ δ`) preserves `DFSInv`. -/
private theorem dfsInv_step_pos {phys : Multigraph} {D : StateGraph phys}
    {NH : NormalizedHierarchy D} {X : Fin NH.K}
    {outLight : Fin NH.K → List (LightArcRec NH.K D.M)}
    {st : DFSState NH.K D.N} {rb : Option ℕ} (hinv : DFSInv NH X outLight st rb)
    {p q : Fin D.N} (hp : st.curPos = some p) {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hdist : phys.dist (D.proj p) (D.proj q) ≤ (δ : WithTop ℝ)) :
    DFSInv NH X outLight { st with tourLen := st.tourLen + δ, curPos := some q } rb :=
  { fin_nodup := hinv.fin_nodup
    fin_child := hinv.fin_child
    vis_rank_or_fin := hinv.vis_rank_or_fin
    rep_below := hinv.rep_below
    mark_bounds := fun u hu => ⟨(hinv.mark_bounds u hu).1, by linarith [(hinv.mark_bounds u hu).2]⟩
    tourLen_nonneg := by linarith [hinv.tourLen_nonneg]
    cur_dist := fun q' hq' u hu => by
      cases Option.some.inj hq'
      have h1 := hinv.cur_dist p hp u hu
      have htri := phys.dist_triangle (D.proj (st.rep u)) (D.proj p) (D.proj q)
      refine htri.trans ((add_le_add h1 hdist).trans ?_)
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)
    adj_gaps := hinv.adj_gaps
    topo_fin := hinv.topo_fin }

/-- Helper: `fDist` inside any node `u` is certified and bounded by `2 * NH.S u` along cyclic preorder. -/
private theorem fDist_certified_below {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (u : Fin NH.K) {x y : Fin D.N}
    (hx : NH.forest.IsAncestor u (NH.leaf x)) (hy : NH.forest.IsAncestor u (NH.leaf y)) :
    phys.dist (D.proj x) (D.proj y) ≤ (fDist NH x y : WithTop ℝ) := by
  obtain ⟨r, _, hr_anc, _, _⟩ := NH.fSubtree_spec u
  have hsame : NH.F.sameComponent x y :=
    (NH.F.sameComponent_iff_exists_common x y).mpr ⟨r, hr_anc x hx, hr_anc y hy⟩
  have hl_ne : NH.F.lca x y ≠ none := fun h => ((NH.F.lca_eq_none_iff x y).mp h) hsame
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hl_ne
  exact phys_dist_le_fDist NH hw

set_option maxHeartbeats 2400000 in
/-- Main recursive specification of `dfsChild` (Lemma 4.4 core engine). -/
private theorem dfsChild_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fIdx : TreeQueryIndex NH.F)
    (fPre : Fin D.N → Fin D.N)
    (hsub_int : ∀ z : Fin D.N, ∃ lo hi : ℕ, ∀ x : Fin D.N, NH.F.IsAncestor z x ↔ lo ≤ (fPre x).val ∧ (fPre x).val < hi)
    (X : Fin NH.K) (hXI : NH.isInternal X = true)
    (outLight : Fin NH.K → List (LightArcRec NH.K D.M))
    (hol_good : ∀ c a, a ∈ outLight c →
      NH.forest.parent c = some X →
      a.X = X ∧ a.c1 = c ∧ NH.forest.parent a.c2 = some X ∧ a.c1 ≠ a.c2 ∧
      NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
      NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu X)
    (hol_sort : ∀ c, (outLight c).Pairwise (fun a1 a2 => (fPre (D.src a1.e)).val ≤ (fPre (D.src a2.e)).val))
    (outArr : Fin NH.K → ℕ → Option (LightArcRec NH.K D.M))
    (outLen : Fin NH.K → ℕ)
    (houtArr : ∀ c j (hj : j < (outLight c).length), outArr c j = some ((outLight c)[j]'hj))
    (houtLen : ∀ c, outLen c = (outLight c).length)
    (arcStart : Fin D.M → ℕ)
    (harcStart : ∀ c a, a ∈ outLight c → NH.forest.parent c = some X →
      arcStart a.e = cyclicStartSpec NH fPre (outLight a.c2) (fPre (D.dst a.e)).val) :
    ∀ (rem : ℕ) (c : Fin NH.K) (xc : Fin D.N) (startIdx : ℕ) (st : DFSState NH.K D.N),
      NH.forest.parent c = some X →
      st.visited c = false →
      NH.forest.IsAncestor c (NH.leaf xc) →
      startIdx = cyclicStartSpec NH fPre (outLight c) (fPre xc).val →
      st.curPos = some xc →
      (unvisChildren NH X st).card ≤ rem →
      DFSInv NH X outLight st (some (NH.childRank X c)) →
      let st' := (dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c xc startIdx st).val
      -- 1. `DFSInv` preserved with the same `rankBound` (actually `vis \ fin` is unchanged!)
      DFSInv NH X outLight st' (some (NH.childRank X c)) ∧
      -- 2. `c` is now finished, `st'.curPos = some xc`, and `st'.rep c = xc`
      c ∈ st'.finished ∧ st'.curPos = some xc ∧ st'.rep c = xc ∧
      -- 3. Monotonicity of `visited`, `finished`, and preservation of existing `rep`/`mark`/non-`X` nodes
      visChildren NH X st ⊆ visChildren NH X st' ∧
      (∀ u, u ∈ st.finished → u ∈ st'.finished ∧ st'.mark u = st.mark u ∧ st'.rep u = st.rep u) ∧
      (∀ u, NH.forest.parent u ≠ some X →
        st'.visited u = st.visited u ∧ st'.rep u = st.rep u ∧ st'.mark u = st.mark u) ∧
      (∀ u, NH.forest.parent u = some X → st'.visited u = true → u ∉ st'.finished →
        st.visited u = true ∧ u ∉ st.finished) ∧
      (∀ u, NH.forest.parent u = some X → st.visited u = true →
        st'.rep u = st.rep u ∧ (u ∉ st.finished → u ∉ st'.finished)) ∧
      -- 4. Tour length increment bound (Lemma 4.4!)
      st'.tourLen - st.tourLen ≤
        (∑ u ∈ visChildren NH X st' \ visChildren NH X st, 2 * NH.S u) +
        2 * (((visChildren NH X st' \ visChildren NH X st).card - 1 : ℕ) : ℝ) * NH.nu X ∧
      -- 5. Cost bound!
      (dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c xc startIdx st).cost ≤
        ∑ u ∈ visChildren NH X st' \ visChildren NH X st, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) := by
  have hκpos := treeQueryOverhead_pos
  intro rem
  induction rem with
  | zero =>
    intro c xc startIdx st hpc hvis _ _ _ hcard _
    exfalso
    have hmem : c ∈ unvisChildren NH X st :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc, hvis⟩
    have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
    first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
  | succ rem ih =>
    intro c xc startIdx st hpc hvis hxc hstart hpos hcard hinv
    -- State `st0` right after marking `c` visited:
    let st0 : DFSState NH.K D.N :=
      { st with
        visited := Function.update st.visited c true
        rep := Function.update st.rep c xc
        curPos := some xc }
    have hc_not_fin : c ∉ st.finished := fun hm => by
      have := (hinv.fin_child c hm).2; rw [hvis] at this; exact Bool.noConfusion this
    have hvis0 : visChildren NH X st0 = insert c (visChildren NH X st) := by
      ext u; simp only [visChildren, st0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases huc : u = c
      · subst huc; simp [hpc, hvis]
      · simp [Function.update_of_ne huc, huc]
    have hc_not_vis : c ∉ visChildren NH X st := by
      simp [visChildren, hvis]
    have hunvis0 : (unvisChildren NH X st0).card ≤ rem := by
      have heq : unvisChildren NH X st0 = (unvisChildren NH X st).erase c := by
        ext u; simp only [unvisChildren, st0, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases huc : u = c
        · subst huc; simp
        · simp [Function.update_of_ne huc, huc]
      have hmem : c ∈ unvisChildren NH X st := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc, hvis⟩
      rw [heq, Finset.card_erase_of_mem hmem]; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    have hinv0 : DFSInv NH X outLight st0 (some (NH.childRank X c + 1)) :=
      { fin_nodup := hinv.fin_nodup
        fin_child := fun u hu => by
          have := hinv.fin_child u hu
          refine ⟨this.1, ?_⟩
          dsimp only [st0]; by_cases h : u = c
          · subst h; exact absurd hu hc_not_fin
          · rw [Function.update_of_ne h]; exact this.2
        vis_rank_or_fin := fun u hpu hvu hunf => by
          dsimp only [st0] at hvu
          by_cases h : u = c
          · subst h; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
          · rw [Function.update_of_ne h] at hvu
            have := hinv.vis_rank_or_fin u hpu hvu hunf; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
        rep_below := fun u hpu hvu => by
          dsimp only [st0] at hvu ⊢
          by_cases h : u = c
          · subst h; rw [Function.update_self]; exact hxc
          · rw [Function.update_of_ne h] at hvu ⊢; exact hinv.rep_below u hpu hvu
        mark_bounds := hinv.mark_bounds
        tourLen_nonneg := hinv.tourLen_nonneg
        cur_dist := fun p hp u hu => by
          have hne : u ≠ c := fun h => hc_not_fin (h ▸ hu)
          dsimp only [st0] at hp ⊢
          rw [Function.update_of_ne hne]
          exact hinv.cur_dist p (by rw [hpos]; exact hp) u hu
        adj_gaps := fun t ht => by
          dsimp only [st0] at ht ⊢
          have h1 := hinv.adj_gaps t ht
          have hne1 : st.finished[t]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) ≠ c := fun h => hc_not_fin (h ▸ List.getElem_mem _)
          have hne2 : st.finished[t + 1]'ht ≠ c := fun h => hc_not_fin (h ▸ List.getElem_mem _)
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact h1
        topo_fin := hinv.topo_fin }
    -- Prove loop invariant for `dfsChild.scanLoop`!
    set deg := outLen c
    have hdeg_eq : deg = (outLight c).length := houtLen c
    -- Rotated list of outgoing light arcs of `c`:
    let rotArcs : List (LightArcRec NH.K D.M) :=
      (outLight c).drop startIdx ++ (outLight c).take startIdx
    have hrot_len : rotArcs.length = deg := by
      dsimp only [rotArcs]; rw [List.length_append, List.length_drop, List.length_take, hdeg_eq]
      by_cases h0 : (outLight c).length = 0
      · simp [h0]
      · have hlt : startIdx < (outLight c).length := by
          rw [hstart]; exact cyclicStartSpec_lt NH fPre (outLight c) (fPre xc).val (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
        first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    have hrot_get : ∀ (j : ℕ) (hj : j < deg),
        outArr c (if deg = 0 then 0 else (startIdx + j) % deg) = some (rotArcs[j]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))) := by
      intro j hj
      have hdeg_pos : 0 < deg := by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
      have hdeg_ne : deg ≠ 0 := by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
      simp only [hdeg_ne, ↓reduceIte]
      have hmod_lt : (startIdx + j) % deg < (outLight c).length := by rw [← hdeg_eq]; exact Nat.mod_lt _ hdeg_pos
      rw [houtArr c _ hmod_lt]
      congr 1
      have hlt : startIdx < (outLight c).length := by
        rw [hstart]; exact cyclicStartSpec_lt NH fPre (outLight c) (fPre xc).val (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
      dsimp only [rotArcs]
      by_cases h1 : j < (outLight c).length - startIdx
      · rw [List.getElem_append_left (by rw [List.length_drop]; exact h1), List.getElem_drop]
        congr 1; rw [Nat.mod_eq_of_lt (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))]
      · rw [List.getElem_append_right (by rw [List.length_drop]; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])), List.getElem_take]
        congr 1
        have hsum : startIdx + j = (j - ((outLight c).length - startIdx)) + deg := by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])), List.length_drop]
    -- Induction on `left` for `dfsChild.scanLoop`!
    -- Track `selectedTails : List (Fin D.N)` (a sublist of `(rotArcs.drop step).map src`) so we can bound the `F`-moves!
    have hscan_spec : ∀ (left step : ℕ) (pos : Fin D.N) (s : DFSState NH.K D.N),
        left + step = deg →
        NH.forest.IsAncestor c (NH.leaf pos) →
        s.curPos = some pos →
        (unvisChildren NH X s).card ≤ rem →
        DFSInv NH X outLight s (some (NH.childRank X c + 1)) →
        visChildren NH X st0 ⊆ visChildren NH X s →
        (∀ u, NH.forest.parent u = some X → s.visited u = true → u ∉ s.finished →
          st0.visited u = true ∧ u ∉ st0.finished) →
        let res := (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg left step pos s).val
        let posE := res.1; let sE := res.2
        NH.forest.IsAncestor c (NH.leaf posE) ∧
        sE.curPos = some posE ∧
        DFSInv NH X outLight sE (some (NH.childRank X c + 1)) ∧
        visChildren NH X s ⊆ visChildren NH X sE ∧
        (∀ u, u ∈ s.finished → u ∈ sE.finished ∧ sE.mark u = s.mark u ∧ sE.rep u = s.rep u) ∧
        (∀ u, NH.forest.parent u ≠ some X → sE.visited u = s.visited u ∧ sE.rep u = s.rep u ∧ sE.mark u = s.mark u) ∧
        (∀ u, NH.forest.parent u = some X → sE.visited u = true → u ∉ sE.finished →
          s.visited u = true ∧ u ∉ s.finished) ∧
        (∀ u, NH.forest.parent u = some X → s.visited u = true →
          sE.rep u = s.rep u ∧ (u ∉ s.finished → u ∉ sE.finished)) ∧
        (∀ j (hj : step ≤ j) (hj2 : j < deg), sE.visited (rotArcs[j]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))).c2 = true) ∧
        -- Tour length decomposed into `F`-moves along a sublist `sel` of `(rotArcs.drop step).map src`,
        -- plus recursive `dfsChild` subtrees + tree arcs!
        (∃ sel : List (Fin D.N),
          sel.Sublist ((rotArcs.drop step).map fun a => D.src a.e) ∧
          (sel = [] ∧ posE = pos ∨ sel.getLast? = some posE) ∧
          sE.tourLen - s.tourLen + fDist NH posE xc ≤
            closedWalkFDist NH xc pos sel +
            (∑ u ∈ visChildren NH X sE \ visChildren NH X s, 2 * NH.S u) +
            2 * ((visChildren NH X sE \ visChildren NH X s).card : ℝ) * NH.nu X) ∧
        -- Cost bound!
        (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg left step pos s).cost ≤
          32 * treeQueryOverhead * left + ∑ u ∈ visChildren NH X sE \ visChildren NH X s, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) := by
      as_aux_lemma =>
        intro left
        induction left with
        | zero =>
          intro step pos s hsum hpos_c hcur hunv hinv_s _ _
          simp only [dfsChild.scanLoop, Comp.pure_val, Comp.pure_cost]
          refine ⟨hpos_c, hcur, hinv_s, Finset.Subset.refl _, fun u hu => ⟨hu, trivial, trivial⟩,
            fun u _ => ⟨trivial, trivial, trivial⟩, fun u _ hv hnf => ⟨hv, hnf⟩, fun u _ _ => ⟨trivial, fun hnf => hnf⟩,
            fun j hj hj2 => by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]), ?_, by simp⟩
          refine ⟨[], List.nil_sublist _, Or.inl ⟨rfl, trivial⟩, ?_⟩
          simp [closedWalkFDist]
        | succ left ihl =>
          intro step pos s hsum hpos_c hcur hunv hinv_s hvis_sub hact_s
          have hstep_lt : step < deg := by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
          have hrot_step := hrot_get step hstep_lt
          set a := rotArcs[step]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
          have ha_mem : a ∈ outLight c := by
            have hm : a ∈ rotArcs := List.getElem_mem _
            dsimp only [rotArcs] at hm
            rcases List.mem_append.mp hm with h | h
            · exact List.mem_of_mem_drop h
            · exact List.mem_of_mem_take h
          have hag := hol_good c a ha_mem hpc
          have hdrop_eq : rotArcs.drop step = a :: rotArcs.drop (step + 1) := by
            rw [← List.getElem_cons_drop (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]) : step < rotArcs.length)]
          simp only [dfsChild.scanLoop, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
          rw [hrot_step]
          by_cases hvis_c2 : s.visited a.c2 = true
          · simp only [hvis_c2, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost, ↓reduceIte]
            have hrec := ihl (step + 1) pos s (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hpos_c hcur hunv hinv_s hvis_sub hact_s
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
              hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
            · intro j hj1 hj2
              rcases eq_or_lt_of_le hj1 with rfl | hlt
              · have hm : a.c2 ∈ visChildren NH X s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hag.2.2.1, hvis_c2⟩
                exact (Finset.mem_filter.mp (hrec.2.2.2.1 hm)).2.2
              · exact hrec.2.2.2.2.2.2.2.2.1 j (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hj2
            · obtain ⟨sel, hsel_sub, hsel_end, hsel_len⟩ := hrec.2.2.2.2.2.2.2.2.2.1
              refine ⟨sel, ?_, hsel_end, hsel_len⟩
              rw [hdrop_eq, List.map_cons]; exact List.Sublist.cons _ hsel_sub
            · have hc := hrec.2.2.2.2.2.2.2.2.2.2; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
          · have hvis_c2_f : s.visited a.c2 = false := Bool.eq_false_iff.mpr hvis_c2
            simp only [hvis_c2_f, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
              Comp.emit_val, Comp.emit_cost, Comp.realAdd_val, Comp.realAdd_cost]
            have hfd_s := fDistComp_spec fIdx pos (D.src a.e)
            rw [hfd_s.1]
            have hne_c : c ≠ a.c2 := hag.2.1 ▸ hag.2.2.2.1
            have hsrc_c : NH.forest.IsAncestor c (NH.leaf (D.src a.e)) := hag.2.1 ▸ hag.2.2.2.2.1
            have hlt_rank : NH.childRank X c < NH.childRank X a.c2 :=
              NH.light_acyclic X c a.c2 a.e hXI hpc hag.2.2.1 hne_c hsrc_c hag.2.2.2.2.2.1 hag.2.2.2.2.2.2
            -- Build intermediate state `sPre` at `D.dst a.e` before recursing into `a.c2`:
            let sMid : DFSState NH.K D.N :=
              { s with tourLen := s.tourLen + fDist NH pos (D.src a.e), curPos := some (D.src a.e) }
            have hinv_mid : DFSInv NH X outLight sMid (some (NH.childRank X c + 1)) :=
              dfsInv_step_pos hinv_s hcur (fDist_nonneg NH pos (D.src a.e))
                (fDist_certified_below NH c hpos_c hsrc_c)
            let sPre : DFSState NH.K D.N :=
              { s with tourLen := s.tourLen + fDist NH pos (D.src a.e) + D.len a.e, curPos := some (D.dst a.e) }
            have hinv_pre_base : DFSInv NH X outLight sPre (some (NH.childRank X c + 1)) :=
              dfsInv_step_pos hinv_mid rfl (D.len_nonneg a.e) (D.arc_feasible a.e)
            have hinv_pre : DFSInv NH X outLight sPre (some (NH.childRank X a.c2)) :=
              { fin_nodup := hinv_pre_base.fin_nodup
                fin_child := hinv_pre_base.fin_child
                vis_rank_or_fin := fun u hpu hvu hunf => by
                  have := hinv_pre_base.vis_rank_or_fin u hpu hvu hunf; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
                rep_below := hinv_pre_base.rep_below
                mark_bounds := hinv_pre_base.mark_bounds
                tourLen_nonneg := hinv_pre_base.tourLen_nonneg
                cur_dist := hinv_pre_base.cur_dist
                adj_gaps := hinv_pre_base.adj_gaps
                topo_fin := hinv_pre_base.topo_fin }
            have hchild := ih a.c2 (D.dst a.e) (arcStart a.e) sPre
              hag.2.2.1 hvis_c2_f hag.2.2.2.2.2.1 (harcStart c a ha_mem hpc) rfl hunv hinv_pre
            set sAfter := (dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem a.c2 (D.dst a.e) (arcStart a.e) sPre).val
            -- Build `sBack` after traversing `a.e` backward to `D.src a.e`:
            let sBack : DFSState NH.K D.N :=
              { sAfter with tourLen := sAfter.tourLen + D.len a.e, curPos := some (D.src a.e) }
            have hinv_after_c : DFSInv NH X outLight sAfter (some (NH.childRank X c + 1)) :=
              { fin_nodup := hchild.1.fin_nodup
                fin_child := hchild.1.fin_child
                vis_rank_or_fin := fun u hpu hvu hunf => by
                  have ⟨hv_pre, hnf_pre⟩ := hchild.2.2.2.2.2.2.2.1 u hpu hvu hunf
                  exact hinv_s.vis_rank_or_fin u hpu hv_pre hnf_pre
                rep_below := hchild.1.rep_below
                mark_bounds := hchild.1.mark_bounds
                tourLen_nonneg := hchild.1.tourLen_nonneg
                cur_dist := hchild.1.cur_dist
                adj_gaps := hchild.1.adj_gaps
                topo_fin := hchild.1.topo_fin }
            have hdist_back : phys.dist (D.proj (D.dst a.e)) (D.proj (D.src a.e)) ≤ (D.len a.e : WithTop ℝ) := by
              rw [phys.dist_comm]; exact D.arc_feasible a.e
            have hinv_back : DFSInv NH X outLight sBack (some (NH.childRank X c + 1)) :=
              dfsInv_step_pos hinv_after_c hchild.2.2.1 (D.len_nonneg a.e) hdist_back
            have hvis_s_after : visChildren NH X s ⊆ visChildren NH X sBack := hchild.2.2.2.2.1
            have hunv_back : (unvisChildren NH X sBack).card ≤ rem := by
              have hsub : unvisChildren NH X sBack ⊆ unvisChildren NH X s := by
                intro u hu
                have hm := Finset.mem_filter.mp hu
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1, ?_⟩
                cases hv0 : s.visited u with
                | false => rfl
                | true =>
                  exfalso
                  have h1 := hvis_s_after (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1, hv0⟩)
                  have h2 := (Finset.mem_filter.mp h1).2.2
                  rw [hm.2.2] at h2; exact Bool.noConfusion h2
              exact le_trans (Finset.card_le_card hsub) hunv
            have hact_back : ∀ u, NH.forest.parent u = some X → sBack.visited u = true → u ∉ sBack.finished →
                st0.visited u = true ∧ u ∉ st0.finished := by
              intro u hpu hvu hnf
              have h1 := hchild.2.2.2.2.2.2.2.1 u hpu hvu hnf
              exact hact_s u hpu h1.1 h1.2
            have hrec := ihl (step + 1) (D.src a.e) sBack (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hsrc_c rfl
              hunv_back hinv_back (Finset.Subset.trans hvis_sub hvis_s_after) hact_back
            set sE := (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg left (step + 1) (D.src a.e) sBack).val.2
            set posE := (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg left (step + 1) (D.src a.e) sBack).val.1
            have hdisj_v : Disjoint (visChildren NH X sBack \ visChildren NH X s) (visChildren NH X sE \ visChildren NH X sBack) := by
              rw [Finset.disjoint_left]; intro u h1 h2
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
            have hunion_v : (visChildren NH X sBack \ visChildren NH X s) ∪ (visChildren NH X sE \ visChildren NH X sBack) =
                visChildren NH X sE \ visChildren NH X s := by
              ext u; simp only [Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
                · exact ⟨hrec.2.2.2.1 h1, h2⟩
                · exact ⟨h1, fun hs => by exact absurd (hvis_s_after hs) (by assumption)⟩
              · rintro ⟨h1, h2⟩
                by_cases hb : u ∈ visChildren NH X sBack
                · exact Or.inl ⟨hb, h2⟩
                · exact Or.inr ⟨h1, hb⟩
            have hc2_in_diff : a.c2 ∈ visChildren NH X sBack \ visChildren NH X s := by
              refine Finset.mem_sdiff.mpr ⟨?_, by simp [visChildren, hvis_c2_f]⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hag.2.2.1, (hchild.1.fin_child a.c2 hchild.2.1).2⟩
            have hcard_pos : 1 ≤ (visChildren NH X sBack \ visChildren NH X s).card :=
              Finset.card_pos.mpr ⟨a.c2, hc2_in_diff⟩
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, Finset.Subset.trans hvis_s_after hrec.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro u hu
              have h1 := hchild.2.2.2.2.2.1 u hu
              have h2 := hrec.2.2.2.2.1 u h1.1
              exact ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
            · intro u hu
              have h1 := hchild.2.2.2.2.2.2.1 u hu
              have h2 := hrec.2.2.2.2.2.1 u hu
              exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
            · intro u hpu hvu hnf
              have h1 := hrec.2.2.2.2.2.2.1 u hpu hvu hnf
              exact hchild.2.2.2.2.2.2.2.1 u hpu h1.1 h1.2
            · intro u hpu hvu
              have h1 := hchild.2.2.2.2.2.2.2.2.1 u hpu hvu
              have hvu' : sBack.visited u = true :=
                (Finset.mem_filter.mp (hvis_s_after (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu, hvu⟩))).2.2
              have h2 := hrec.2.2.2.2.2.2.2.1 u hpu hvu'
              exact ⟨h2.1.trans h1.1, fun hnf => h2.2 (h1.2 hnf)⟩
            · intro j hj1 hj2
              rcases eq_or_lt_of_le hj1 with rfl | hlt
              · have hm := Finset.mem_sdiff.mp hc2_in_diff
                exact (Finset.mem_filter.mp (hrec.2.2.2.1 hm.1)).2.2
              · exact hrec.2.2.2.2.2.2.2.2.1 j (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hj2
            · -- Tour length bound!
              obtain ⟨sel', hsel'_sub, hsel'_end, hsel'_len⟩ := hrec.2.2.2.2.2.2.2.2.2.1
              refine ⟨D.src a.e :: sel', ?_, ?_, ?_⟩
              · rw [hdrop_eq, List.map_cons]; exact List.Sublist.cons_cons _ hsel'_sub
              · right
                rcases hsel'_end with ⟨hsel_nil, hpos_eq⟩ | hl'
                · rw [hsel_nil]; dsimp only [posE]; rw [hpos_eq]; rfl
                · cases sel' with
                  | nil => cases hl'
                  | cons _ _ => simpa using hl'
              · simp only [closedWalkFDist]
                have hch_len := hchild.2.2.2.2.2.2.2.2.2.1
                have hsum_S : (∑ u ∈ visChildren NH X sBack \ visChildren NH X s, 2 * NH.S u) +
                    (∑ u ∈ visChildren NH X sE \ visChildren NH X sBack, 2 * NH.S u) =
                    ∑ u ∈ visChildren NH X sE \ visChildren NH X s, 2 * NH.S u := by
                  rw [← Finset.sum_union hdisj_v, hunion_v]
                have hcard_add : ((visChildren NH X sBack \ visChildren NH X s).card - 1 : ℕ) + 1 +
                    (visChildren NH X sE \ visChildren NH X sBack).card =
                    (visChildren NH X sE \ visChildren NH X s).card := by
                  have := Finset.card_union_of_disjoint hdisj_v
                  rw [hunion_v] at this; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
                have hcard_R : (((visChildren NH X sBack \ visChildren NH X s).card - 1 : ℕ) : ℝ) + 1 +
                    ((visChildren NH X sE \ visChildren NH X sBack).card : ℝ) =
                    ((visChildren NH X sE \ visChildren NH X s).card : ℝ) := by
                  exact_mod_cast hcard_add
                have hlen_lt : D.len a.e < NH.nu X := hag.2.2.2.2.2.2
                have hsback_t : sBack.tourLen = sAfter.tourLen + D.len a.e := rfl
                have hspre_t : sPre.tourLen = s.tourLen + fDist NH pos (D.src a.e) + D.len a.e := rfl
                have hvs_eq : visChildren NH X sPre = visChildren NH X s := rfl
                have hvback_eq : visChildren NH X sBack = visChildren NH X sAfter := rfl
                rw [hvs_eq, ← hvback_eq, hspre_t] at hch_len
                rw [hsback_t] at hsel'_len
                nlinarith [NH.nu_pos X hXI]
            · -- Cost bound!
              have hch_cost := hchild.2.2.2.2.2.2.2.2.2.2
              have hrec_cost : (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg left (step + 1) (D.src a.e) sBack).cost ≤
                  32 * treeQueryOverhead * left + ∑ u ∈ visChildren NH X sE \ visChildren NH X sBack, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) :=
                hrec.2.2.2.2.2.2.2.2.2.2
              have hsum_c : (∑ u ∈ visChildren NH X sBack \ visChildren NH X s, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length)) +
                  (∑ u ∈ visChildren NH X sE \ visChildren NH X sBack, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length)) =
                  ∑ u ∈ visChildren NH X sE \ visChildren NH X s, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) := by
                rw [← Finset.sum_union hdisj_v, hunion_v]
              have hfd_c := hfd_s.2
              have hvback_eq : visChildren NH X sBack = visChildren NH X sAfter := rfl
              have hvs_eq : visChildren NH X sPre = visChildren NH X s := rfl
              rw [hvs_eq, ← hvback_eq] at hch_cost
              change 1 + (1 + ((fDistComp fIdx (fRootDistSpec NH) pos (D.src a.e)).cost +
                (1 + (1 + (1 + ((dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem a.c2 (D.dst a.e) (arcStart a.e) sPre).cost +
                (1 + (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg left (step + 1) (D.src a.e) sBack).cost))))))) ≤
                32 * treeQueryOverhead * (left + 1) + ∑ u ∈ visChildren NH X sE \ visChildren NH X s, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length)
              first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    -- Apply `hscan_spec` to `(deg, 0, xc, st0)` and close the final return-to-`xc` step!
    have hscan := hscan_spec deg 0 xc st0 (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hxc rfl hunvis0 hinv0 (Finset.Subset.refl _)
      (fun u _ hv hnf => ⟨hv, hnf⟩)
    set resScan := (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg deg 0 xc st0).val
    set posEnd := resScan.1
    set st1 := resScan.2
    have hfd_back := fDistComp_spec fIdx posEnd xc
    let tEnd : ℝ := st1.tourLen + fDist NH posEnd xc
    let stF : DFSState NH.K D.N :=
      { st1 with
        tourLen := tEnd
        curPos := some xc
        mark := Function.update st1.mark c tEnd
        finished := c :: st1.finished }
    have hstF_eq : (dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart (rem + 1) c xc startIdx st).val = stF := by
      simp only [dfsChild, Comp.bind_val', Comp.emitN_val, Comp.realAdd_val, hfd_back.1, st0, deg, resScan, posEnd, st1, tEnd, stF]
    have hcost_eq : (dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart (rem + 1) c xc startIdx st).cost =
        2 + (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg deg 0 xc st0).cost +
          (fDistComp fIdx (fRootDistSpec NH) posEnd xc).cost + 1 + 2 := by
      simp only [dfsChild, Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost,
        Comp.realAdd_val, Comp.realAdd_cost, st0, deg, resScan, posEnd, st1]
      first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    rw [hstF_eq, hcost_eq]
    have hc_vis_pair := hscan.2.2.2.2.2.2.2.1 c hpc (by simp [st0])
    have hc_not_fin1 : c ∉ st1.finished := hc_vis_pair.2 hc_not_fin
    have hc_rep1 : st1.rep c = xc := by rw [hc_vis_pair.1]; simp [st0]
    have hc_vis1 : st1.visited c = true :=
      (Finset.mem_filter.mp (hscan.2.2.2.1 (by rw [hvis0]; exact Finset.mem_insert_self _ _))).2.2
    -- Intermediate state `stRet` after returning from `posEnd` to `xc`:
    let stRet : DFSState NH.K D.N := { st1 with tourLen := tEnd, curPos := some xc }
    have hinv_ret : DFSInv NH X outLight stRet (some (NH.childRank X c + 1)) :=
      dfsInv_step_pos hscan.2.2.1 hscan.2.1 (fDist_nonneg NH posEnd xc)
        (fDist_certified_below NH c hscan.1 hxc)
    -- Every outgoing light arc `a ∈ outLight c` has `a.c2 ∈ st1.finished`!
    have hout_fin : ∀ a ∈ outLight c, a.c2 ∈ st1.finished := by
      intro a ha
      have ha_rot : a ∈ rotArcs := by
        dsimp only [rotArcs]; rw [List.mem_append]
        have h1 := List.take_append_drop startIdx (outLight c)
        rw [← h1, List.mem_append] at ha
        exact ha.symm
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ha_rot
      have hvis_a : st1.visited a.c2 = true := by
        have h := hscan.2.2.2.2.2.2.2.2.1 j (Nat.zero_le _) (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
        rwa [← hjeq]
      by_contra hnf
      have hag := hol_good c a ha hpc
      have hrank_lt : NH.childRank X a.c2 < NH.childRank X c + 1 :=
        hscan.2.2.1.vis_rank_or_fin a.c2 hag.2.2.1 hvis_a hnf
      have hrank_gt : NH.childRank X c < NH.childRank X a.c2 :=
        NH.light_acyclic X c a.c2 a.e hXI hpc hag.2.2.1 (hag.2.1 ▸ hag.2.2.2.1) (hag.2.1 ▸ hag.2.2.2.2.1)
          hag.2.2.2.2.2.1 hag.2.2.2.2.2.2
      first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    -- Prove `DFSInv NH X outLight stF (some (NH.childRank X c))`!
    have hinvF : DFSInv NH X outLight stF (some (NH.childRank X c)) :=
      { fin_nodup := List.nodup_cons.mpr ⟨hc_not_fin1, hinv_ret.fin_nodup⟩
        fin_child := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | h1
          · exact ⟨hpc, hc_vis1⟩
          · exact hinv_ret.fin_child u h1
        vis_rank_or_fin := fun u hpu hvu hunf => by
          have hne_c : u ≠ c := fun h => hunf (h ▸ List.mem_cons_self ..)
          have hnf1 : u ∉ st1.finished := fun hm => hunf (List.mem_cons_of_mem _ hm)
          have ⟨hv0, hnf0⟩ := hscan.2.2.2.2.2.2.1 u hpu hvu hnf1
          dsimp only [st0] at hv0
          rw [Function.update_of_ne hne_c] at hv0
          exact hinv.vis_rank_or_fin u hpu hv0 hnf0
        rep_below := hinv_ret.rep_below
        mark_bounds := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | h1
          · simp only [stF, Function.update_self]; exact ⟨hinv_ret.tourLen_nonneg, le_refl _⟩
          · have hne : u ≠ c := fun h => hc_not_fin1 (h ▸ h1)
            simp only [stF, Function.update_of_ne hne]
            exact hinv_ret.mark_bounds u h1
        tourLen_nonneg := hinv_ret.tourLen_nonneg
        cur_dist := fun p hp u hu => by
          cases Option.some.inj hp
          rcases List.mem_cons.mp hu with rfl | h1
          · simp only [stF, Function.update_self, sub_self, WithTop.coe_zero, hc_rep1]
            rw [phys.dist_self]; exact le_refl _
          · have hne : u ≠ c := fun h => hc_not_fin1 (h ▸ h1)
            simp only [stF, Function.update_of_ne hne]
            exact hinv_ret.cur_dist xc rfl u h1
        adj_gaps := fun t ht => by
          cases t with
          | zero =>
            simp only [stF, List.getElem_cons_zero, List.getElem_cons_succ]
            have h0lt : 0 < st1.finished.length := by simp [stF] at ht; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
            set prev := st1.finished[0]'h0lt
            have hprev_mem : prev ∈ st1.finished := List.getElem_mem h0lt
            have hprev_ne : prev ≠ c := fun h => hc_not_fin1 (h ▸ hprev_mem)
            rw [Function.update_self, Function.update_of_ne hprev_ne, hc_rep1]
            refine ⟨(hinv_ret.mark_bounds prev hprev_mem).2, ?_⟩
            rw [phys.dist_comm]
            exact hinv_ret.cur_dist xc rfl prev hprev_mem
          | succ t' =>
            simp only [stF, List.getElem_cons_succ]
            have ht' : t' + 1 < st1.finished.length := by simp [stF] at ht; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
            have h1 := hinv_ret.adj_gaps t' ht'
            have hne1 : st1.finished[t']'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) ≠ c := fun h => hc_not_fin1 (h ▸ List.getElem_mem _)
            have hne2 : st1.finished[t' + 1]'ht' ≠ c := fun h => hc_not_fin1 (h ▸ List.getElem_mem _)
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            exact h1
        topo_fin := fun u hu a ha => by
          rcases List.mem_cons.mp hu with rfl | h1
          · have ha_fin := hout_fin a ha
            have ha_ne : a.c2 ≠ u := fun h => hc_not_fin1 (h ▸ ha_fin)
            refine ⟨List.mem_cons_of_mem _ ha_fin, ?_⟩
            simp only [stF, List.idxOf_cons_self, List.idxOf_cons_ne _ ha_ne.symm]
            first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
          · have h2 := hinv_ret.topo_fin u h1 a ha
            have hu_ne : u ≠ c := fun h => hc_not_fin1 (h ▸ h1)
            have ha_ne : a.c2 ≠ c := fun h => hc_not_fin1 (h ▸ h2.1)
            refine ⟨List.mem_cons_of_mem _ h2.1, ?_⟩
            simp only [stF, List.idxOf_cons_ne _ hu_ne.symm, List.idxOf_cons_ne _ ha_ne.symm]
            have hlt2 : st1.finished.idxOf u < st1.finished.idxOf a.c2 := h2.2
            first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]) }
    -- Prove the Lemma 4.4 tour length increment bound using `fDist_cyclic_path_le_two_sum`!
    have hvis_eq : visChildren NH X stF = visChildren NH X st1 := rfl
    have hvis_sub_all : visChildren NH X st ⊆ visChildren NH X stF :=
      Finset.Subset.trans (by rw [hvis0]; exact Finset.subset_insert _ _) hscan.2.2.2.1
    have hdiff_split : visChildren NH X stF \ visChildren NH X st =
        insert c (visChildren NH X st1 \ visChildren NH X st0) := by
      ext u; simp only [hvis_eq, hvis0, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases huc : u = c
        · exact Or.inl huc
        · exact Or.inr ⟨h1, fun hm => by rcases hm with rfl | hs; exact huc rfl; exact h2 hs⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hscan.2.2.2.1 (by rw [hvis0]; exact Finset.mem_insert_self _ _), hc_not_vis⟩
        · exact ⟨h1, fun hs => h2 (Or.inr hs)⟩
    have hc_not_diff1 : c ∉ visChildren NH X st1 \ visChildren NH X st0 := by
      simp [hvis0]
    have htour_bound : stF.tourLen - st.tourLen ≤
        (∑ u ∈ visChildren NH X stF \ visChildren NH X st, 2 * NH.S u) +
        2 * (((visChildren NH X stF \ visChildren NH X st).card - 1 : ℕ) : ℝ) * NH.nu X := by
      obtain ⟨sel, hsel_sub, _, hsel_len⟩ := hscan.2.2.2.2.2.2.2.2.2.1
      rw [List.drop_zero] at hsel_sub
      -- Bound `closedWalkFDist NH xc xc sel ≤ 2 * NH.S c` using `fDist_cyclic_path_le_two_sum`!
      have hcw_le : closedWalkFDist NH xc xc sel ≤ 2 * NH.S c := by
        obtain ⟨rc, hrc_anc, hrc_root, hrc_closed, hrc_sum⟩ := NH.fSubtree_spec c
        set Tc := Finset.univ.filter (fun x : Fin D.N => NH.forest.IsAncestor c (NH.leaf x))
        have hrc_T : ∀ x ∈ Tc, NH.F.IsAncestor rc x := fun x hx => hrc_root x (Finset.mem_filter.mp hx).2
        have hcl_T : ∀ x ∈ Tc, x ≠ rc → ∀ p, NH.F.parent x = some p → p ∈ Tc := fun x hx hne p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc_closed x p (Finset.mem_filter.mp hx).2 hne hp⟩
        -- Decompose `xc :: sel` as `ys2 ++ ys1` with `ys1 ++ ys2` sorted by `fPre`!
        obtain ⟨l1, l2, hl_eq, hl_sort⟩ := cyclicStartSpec_rotate_sorted NH fPre (outLight c) (hol_sort c) xc
        rw [← hstart] at hl_eq
        have hcyc_decomp : ∃ ys1 ys2 : List (Fin D.N),
            ys2 ++ ys1 = xc :: sel ∧ (ys1 ++ ys2).Pairwise (fun u v => (fPre u).val ≤ (fPre v).val) := by
          have hl_eq' : l2 ++ l1 = xc :: rotArcs.map (fun a => D.src a.e) := by
            simpa [rotArcs, List.map_append] using hl_eq
          have hsub_all : (xc :: sel).Sublist (l2 ++ l1) := by
            rw [hl_eq']; exact List.Sublist.cons_cons xc hsel_sub
          obtain ⟨ys2, ys1, hys_eq, hsub2, hsub1⟩ := List.sublist_append_iff.mp hsub_all
          exact ⟨ys1, ys2, hys_eq.symm, hl_sort.sublist (List.Sublist.append hsub1 hsub2)⟩
        obtain ⟨ys1, ys2, hys_eq, hys_sort⟩ := hcyc_decomp
        have hys_mem : ∀ x ∈ ys2 ++ ys1, x ∈ Tc := by
          intro x hx; rw [hys_eq] at hx
          rcases List.mem_cons.mp hx with rfl | hxm
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc⟩
          · have hm_rot := hsel_sub.subset hxm
            obtain ⟨a, ha_rot, rfl⟩ := List.mem_map.mp hm_rot
            have ha_ol : a ∈ outLight c := by
              dsimp only [rotArcs] at ha_rot
              rcases List.mem_append.mp ha_rot with h | h
              · exact List.mem_of_mem_drop h
              · exact List.mem_of_mem_take h
            have hag := hol_good c a ha_ol hpc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hag.2.1 ▸ hag.2.2.2.2.1⟩
        rw [closedWalkFDist_eq_cycle_sum NH xc sel]
        have hne_ys : ys2 ++ ys1 ≠ [] := by rw [hys_eq]; simp
        have hbound := fDist_cyclic_path_le_two_sum NH (fun x => (fPre x).val) hsub_int Tc rc hrc_T hcl_T
          ys1 ys2 hne_ys hys_mem hys_sort
        have hsum_eq_ys : ∀ (L1 L2 : List (Fin D.N)) (h : L1 = L2) (hne1 : L1 ≠ []) (hne2 : L2 ≠ []),
            (∑ i : Fin L1.length,
              fDist NH (L1[i.val]'i.isLt) (L1[(i.val + 1) % L1.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne1)))) =
            (∑ i : Fin L2.length,
              fDist NH (L2[i.val]'i.isLt) (L2[(i.val + 1) % L2.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne2)))) := by
          intro L1 L2 h _ _; subst h; rfl
        rw [hsum_eq_ys (xc :: sel) (ys2 ++ ys1) hys_eq.symm (List.cons_ne_nil _ _) hne_ys]
        refine hbound.trans ?_
        have herase : Tc.erase rc = Finset.univ.filter (fun z : Fin D.N => NH.forest.IsAncestor c (NH.leaf z) ∧ z ≠ rc) := by
          ext z; simp only [Tc, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [herase]; linarith
      rw [hdiff_split, Finset.sum_insert hc_not_diff1, Finset.card_insert_of_notMem hc_not_diff1, Nat.add_sub_cancel]
      have hstF_t : stF.tourLen = st1.tourLen + fDist NH posEnd xc := rfl
      have hst0_t : st0.tourLen = st.tourLen := rfl
      rw [hstF_t]; linarith
    -- Prove the cost bound!
    have hcost_bound : 2 + (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg deg 0 xc st0).cost +
        (fDistComp fIdx (fRootDistSpec NH) posEnd xc).cost + 1 + 2 ≤
        ∑ u ∈ visChildren NH X stF \ visChildren NH X st, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) := by
      rw [hdiff_split, Finset.sum_insert hc_not_diff1]
      have hsc_c : (dfsChild.scanLoop NH fIdx (fRootDistSpec NH) outArr outLen arcStart rem c startIdx deg deg 0 xc st0).cost ≤
          32 * treeQueryOverhead * deg + ∑ u ∈ visChildren NH X st1 \ visChildren NH X st0, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) :=
        hscan.2.2.2.2.2.2.2.2.2.2
      have hfd_c := hfd_back.2
      first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    refine ⟨hinvF, List.mem_cons_self .., rfl, hc_rep1, hvis_sub_all, ?_, ?_, ?_, ?_, htour_bound, hcost_bound⟩
    · intro u hu
      have h1 := hscan.2.2.2.2.1 u hu
      have hne : u ≠ c := fun h => hc_not_fin1 (h ▸ h1.1)
      have hne0 : u ≠ c := fun h => hc_not_fin (h ▸ hu)
      refine ⟨List.mem_cons_of_mem _ h1.1, ?_, ?_⟩
      · simp only [stF, Function.update_of_ne hne]; exact h1.2.1
      · rw [h1.2.2]; simp [st0, Function.update_of_ne hne0]
    · intro u hpu
      have hne : u ≠ c := fun h => hpu (h ▸ hpc)
      have h1 := hscan.2.2.2.2.2.1 u hpu
      refine ⟨h1.1.trans (by simp [st0, Function.update_of_ne hne]),
        h1.2.1.trans (by simp [st0, Function.update_of_ne hne]),
        by simp only [stF, Function.update_of_ne hne]; exact h1.2.2⟩
    · intro u hpu hvu hunf
      have hne : u ≠ c := fun h => hunf (h ▸ List.mem_cons_self ..)
      have hnf1 : u ∉ st1.finished := fun hm => hunf (List.mem_cons_of_mem _ hm)
      have ⟨hv0, hnf0⟩ := hscan.2.2.2.2.2.2.1 u hpu hvu hnf1
      dsimp only [st0] at hv0
      rw [Function.update_of_ne hne] at hv0
      exact ⟨hv0, hnf0⟩
    · intro u hpu hvu
      have hne : u ≠ c := fun h => by rw [h, hvis] at hvu; exact Bool.noConfusion hvu
      have hv0 : st0.visited u = true := by simp [st0, Function.update_of_ne hne, hvu]
      have h1 := hscan.2.2.2.2.2.2.2.1 u hpu hv0
      refine ⟨h1.1.trans (by simp [st0, Function.update_of_ne hne]), fun hnf hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | h1m
      · exact hne rfl
      · exact h1.2 hnf h1m

/-- Open-walk `F`-distance along a list `rs` (without wrap-around edge). -/
private noncomputable def openWalkFDist {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : Option (Fin D.N) → List (Fin D.N) → ℝ
  | _, [] => 0
  | none, r :: rest => openWalkFDist NH (some r) rest
  | some p, r :: rest => fDist NH p r + openWalkFDist NH (some r) rest

private theorem openWalkFDist_le_closed {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    ∀ (r0 : Fin D.N) (rs : List (Fin D.N)),
      openWalkFDist NH none (r0 :: rs) ≤ closedWalkFDist NH r0 r0 rs := by
  intro r0 rs
  have hgen : ∀ (ys : List (Fin D.N)) (cur : Fin D.N),
      openWalkFDist NH (some cur) ys ≤ closedWalkFDist NH r0 cur ys := by
    intro ys
    induction ys with
    | nil => intro cur; simp [openWalkFDist, closedWalkFDist, fDist_nonneg]
    | cons y rest ih =>
      intro cur
      simp only [openWalkFDist, closedWalkFDist]
      linarith [ih y]
  exact hgen rs r0

/-- Specification of `dfsRootsLoop` for a single internal node `X` (proves Lemma 4.4!). -/
private theorem dfsRootsLoop_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fIdx : TreeQueryIndex NH.F)
    (fPre : Fin D.N → Fin D.N)
    (hsub_int : ∀ z : Fin D.N, ∃ lo hi : ℕ, ∀ x : Fin D.N, NH.F.IsAncestor z x ↔ lo ≤ (fPre x).val ∧ (fPre x).val < hi)
    (X : Fin NH.K) (hXI : NH.isInternal X = true)
    (outLight : Fin NH.K → List (LightArcRec NH.K D.M))
    (hol_good : ∀ c a, a ∈ outLight c → NH.forest.parent c = some X →
      a.X = X ∧ a.c1 = c ∧ NH.forest.parent a.c2 = some X ∧ a.c1 ≠ a.c2 ∧
      NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
      NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu X)
    (hol_sort : ∀ c, (outLight c).Pairwise (fun a1 a2 => (fPre (D.src a1.e)).val ≤ (fPre (D.src a2.e)).val))
    (outArr : Fin NH.K → ℕ → Option (LightArcRec NH.K D.M))
    (outLen : Fin NH.K → ℕ)
    (houtArr : ∀ c j (hj : j < (outLight c).length), outArr c j = some ((outLight c)[j]'hj))
    (houtLen : ∀ c, outLen c = (outLight c).length)
    (provRep : Fin NH.K → Fin D.N)
    (hprov_below : ∀ u, NH.forest.IsAncestor u (NH.leaf (provRep u)))
    (provStart : Fin NH.K → ℕ)
    (hprovStart : ∀ c, provStart c = cyclicStartSpec NH fPre (outLight c) (fPre (provRep c)).val)
    (arcStart : Fin D.M → ℕ)
    (harcStart : ∀ c a, a ∈ outLight c → NH.forest.parent c = some X →
      arcStart a.e = cyclicStartSpec NH fPre (outLight a.c2) (fPre (D.dst a.e)).val)
    (fuel : ℕ) :
    ∀ (cs : List (Fin NH.K)) (prevRoot : Option (Fin D.N)) (st : DFSState NH.K D.N),
      (∀ c ∈ cs, NH.forest.parent c = some X) →
      (unvisChildren NH X st).card ≤ fuel →
      DFSInv NH X outLight st none →
      (prevRoot = none → st.finished = []) →
      (∀ rp, prevRoot = some rp → st.curPos = some rp ∧ NH.forest.IsAncestor X (NH.leaf rp)) →
      let st' := (dfsRootsLoop NH fIdx (fRootDistSpec NH) outArr outLen provRep provStart arcStart fuel cs prevRoot st).val
      DFSInv NH X outLight st' none ∧
      visChildren NH X st ⊆ visChildren NH X st' ∧
      (∀ c ∈ cs, c ∈ st'.finished) ∧
      (∀ u, u ∈ st.finished → u ∈ st'.finished ∧ st'.mark u = st.mark u ∧ st'.rep u = st.rep u) ∧
      (∀ u, NH.forest.parent u ≠ some X →
        st'.visited u = st.visited u ∧ st'.rep u = st.rep u ∧ st'.mark u = st.mark u) ∧
      (∃ roots : List (Fin D.N),
        roots.Sublist (cs.map provRep) ∧
        st'.tourLen - st.tourLen ≤
          openWalkFDist NH prevRoot roots +
          (∑ u ∈ visChildren NH X st' \ visChildren NH X st, 2 * NH.S u) +
          2 * ((visChildren NH X st' \ visChildren NH X st).card : ℝ) * NH.nu X) ∧
      (dfsRootsLoop NH fIdx (fRootDistSpec NH) outArr outLen provRep provStart arcStart fuel cs prevRoot st).cost ≤
        30 * treeQueryOverhead * cs.length + ∑ u ∈ visChildren NH X st' \ visChildren NH X st, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) := by
  have hκpos := treeQueryOverhead_pos
  intro cs
  induction cs with
  | nil =>
    intro prevRoot st _ _ hinv _ _
    simp only [dfsRootsLoop, Comp.pure_val, Comp.pure_cost]
    refine ⟨hinv, Finset.Subset.refl _, (fun _ h => by cases h), fun u hu => ⟨hu, trivial, trivial⟩,
      fun u _ => ⟨trivial, trivial, trivial⟩, ⟨[], List.nil_sublist _, by simp [openWalkFDist]⟩, by simp⟩
  | cons c rest ih =>
    intro prevRoot st hcs hfuel hinv hpr_none hpr_some
    have hpc : NH.forest.parent c = some X := hcs c (List.mem_cons_self ..)
    have hrest_ch : ∀ u ∈ rest, NH.forest.parent u = some X := fun u hu => hcs u (List.mem_cons_of_mem _ hu)
    simp only [dfsRootsLoop, Comp.bind_val', Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
    by_cases hvis_c : st.visited c = true
    · simp only [hvis_c, ↓reduceIte]
      have hrec := ih prevRoot st hrest_ch hfuel hinv hpr_none hpr_some
      have hc_fin : c ∈ st.finished := by
        by_contra hnf; exact hinv.vis_rank_or_fin c hpc hvis_c hnf
      refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_, ?_⟩
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hr
        · exact (hrec.2.2.2.1 u hc_fin).1
        · exact hrec.2.2.1 u hr
      · obtain ⟨roots, hsub, hlen⟩ := hrec.2.2.2.2.2.1
        exact ⟨roots, List.Sublist.cons _ hsub, hlen⟩
      · have := hrec.2.2.2.2.2.2; simp only [List.length_cons]; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    · have hvis_f : st.visited c = false := Bool.eq_false_iff.mpr hvis_c
      simp only [hvis_f, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.bind_cost',
        Comp.emit_val, Comp.emit_cost]
      set rc := provRep c
      have hrc_c : NH.forest.IsAncestor c (NH.leaf rc) := hprov_below c
      have hrc_X : NH.forest.IsAncestor X (NH.leaf rc) :=
        NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hpc) hrc_c
      -- Build `stStart` (after optional `F`-move from `prevRoot` to `rc`):
      set tComp := match prevRoot with
        | none => Comp.pure st.tourLen
        | some rp => Comp.bind (fDistComp fIdx (fRootDistSpec NH) rp rc) fun fd => Comp.realAdd st.tourLen fd
      have htComp_spec :
          tComp.val = (match prevRoot with | none => st.tourLen | some rp => st.tourLen + fDist NH rp rc) ∧
          tComp.cost ≤ 23 * treeQueryOverhead := by
        cases prevRoot with
        | none => simp [tComp]
        | some rp =>
          have hf := fDistComp_spec fIdx rp rc
          simp only [tComp, Comp.bind_val', Comp.bind_cost', Comp.realAdd_val, Comp.realAdd_cost, hf.1]
          exact ⟨trivial, by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])⟩
      let stStart : DFSState NH.K D.N := { st with tourLen := tComp.val, curPos := some rc }
      have hinv_start : DFSInv NH X outLight stStart (some (NH.childRank X c)) := by
        cases prevRoot with
        | none =>
          have hfin_nil := hpr_none rfl
          have ht_eq : tComp.val = st.tourLen := htComp_spec.1
          exact
            { fin_nodup := by rw [hfin_nil]; exact List.nodup_nil
              fin_child := fun _ h => by rw [hfin_nil] at h; cases h
              vis_rank_or_fin := fun u hpu hvu hunf => False.elim (hinv.vis_rank_or_fin u hpu hvu hunf)
              rep_below := hinv.rep_below
              mark_bounds := fun _ h => by rw [hfin_nil] at h; cases h
              tourLen_nonneg := by dsimp only [stStart]; rw [ht_eq]; exact hinv.tourLen_nonneg
              cur_dist := fun _ _ _ h => by rw [hfin_nil] at h; cases h
              adj_gaps := fun t ht => by simp [stStart, hfin_nil] at ht
              topo_fin := fun _ h => by rw [hfin_nil] at h; cases h }
        | some rp =>
          have ⟨hcur_rp, hrp_X⟩ := hpr_some rp rfl
          have ht_eq : tComp.val = st.tourLen + fDist NH rp rc := htComp_spec.1
          have hstep := dfsInv_step_pos hinv hcur_rp (fDist_nonneg NH rp rc)
            (fDist_certified_below NH X hrp_X hrc_X)
          exact
            { fin_nodup := hstep.fin_nodup
              fin_child := hstep.fin_child
              vis_rank_or_fin := fun u hpu hvu hunf => False.elim (hstep.vis_rank_or_fin u hpu hvu hunf)
              rep_below := hstep.rep_below
              mark_bounds := fun u hu => by dsimp only [stStart]; rw [ht_eq]; exact hstep.mark_bounds u hu
              tourLen_nonneg := by dsimp only [stStart]; rw [ht_eq]; exact hstep.tourLen_nonneg
              cur_dist := fun p hp u hu => by dsimp only [stStart] at hp ⊢; rw [ht_eq]; exact hstep.cur_dist p hp u hu
              adj_gaps := hstep.adj_gaps
              topo_fin := hstep.topo_fin }
      have hchild := dfsChild_spec NH fIdx fPre hsub_int X hXI outLight hol_good hol_sort
        outArr outLen houtArr houtLen arcStart harcStart fuel c rc (provStart c) stStart
        hpc hvis_f hrc_c (hprovStart c) rfl hfuel hinv_start
      set stMid := (dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart fuel c rc (provStart c) stStart).val
      have hinv_mid : DFSInv NH X outLight stMid none :=
        { fin_nodup := hchild.1.fin_nodup
          fin_child := hchild.1.fin_child
          vis_rank_or_fin := fun u hpu hvu hunf => by
            have ⟨hv0, hnf0⟩ := hchild.2.2.2.2.2.2.2.1 u hpu hvu hunf
            exact hinv.vis_rank_or_fin u hpu hv0 hnf0
          rep_below := hchild.1.rep_below
          mark_bounds := hchild.1.mark_bounds
          tourLen_nonneg := hchild.1.tourLen_nonneg
          cur_dist := hchild.1.cur_dist
          adj_gaps := hchild.1.adj_gaps
          topo_fin := hchild.1.topo_fin }
      have hvis_sub1 : visChildren NH X st ⊆ visChildren NH X stMid := hchild.2.2.2.2.1
      have hfuel_mid : (unvisChildren NH X stMid).card ≤ fuel := by
        have hsub : unvisChildren NH X stMid ⊆ unvisChildren NH X st := by
          intro u hu; have hm := Finset.mem_filter.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1, ?_⟩
          cases hv0 : st.visited u with
          | false => rfl
          | true =>
            exfalso
            have h1 := (Finset.mem_filter.mp (hvis_sub1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1, hv0⟩))).2.2
            rw [hm.2.2] at h1; exact Bool.noConfusion h1
        exact le_trans (Finset.card_le_card hsub) hfuel
      have hrec := ih (some rc) stMid hrest_ch hfuel_mid hinv_mid (fun h => by cases h)
        (fun rp hrp => by cases Option.some.inj hrp; exact ⟨hchild.2.2.1, hrc_X⟩)
      set stE := (dfsRootsLoop NH fIdx (fRootDistSpec NH) outArr outLen provRep provStart arcStart fuel rest (some rc) stMid).val
      have hdisj_v : Disjoint (visChildren NH X stMid \ visChildren NH X st) (visChildren NH X stE \ visChildren NH X stMid) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hunion_v : (visChildren NH X stMid \ visChildren NH X st) ∪ (visChildren NH X stE \ visChildren NH X stMid) =
          visChildren NH X stE \ visChildren NH X st := by
        ext u; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨hrec.2.1 h1, h2⟩
          · exact ⟨h1, fun hs => h2 (hvis_sub1 hs)⟩
        · rintro ⟨h1, h2⟩
          by_cases hm : u ∈ visChildren NH X stMid
          · exact Or.inl ⟨hm, h2⟩
          · exact Or.inr ⟨h1, hm⟩
      refine ⟨hrec.1, Finset.Subset.trans hvis_sub1 hrec.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hr
        · exact (hrec.2.2.2.1 u hchild.2.1).1
        · exact hrec.2.2.1 u hr
      · intro u hu
        have h1 := hchild.2.2.2.2.2.1 u hu
        have h2 := hrec.2.2.2.1 u h1.1
        exact ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
      · intro u hu
        have h1 := hchild.2.2.2.2.2.2.1 u hu
        have h2 := hrec.2.2.2.2.1 u hu
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
      · obtain ⟨roots', hsub', hlen'⟩ := hrec.2.2.2.2.2.1
        refine ⟨rc :: roots', List.Sublist.cons_cons rc hsub', ?_⟩
        have hch_len := hchild.2.2.2.2.2.2.2.2.2.1
        have hsum_S : (∑ u ∈ visChildren NH X stMid \ visChildren NH X st, 2 * NH.S u) +
            (∑ u ∈ visChildren NH X stE \ visChildren NH X stMid, 2 * NH.S u) =
            ∑ u ∈ visChildren NH X stE \ visChildren NH X st, 2 * NH.S u := by
          rw [← Finset.sum_union hdisj_v, hunion_v]
        have hcard_le : ((visChildren NH X stMid \ visChildren NH X st).card - 1 : ℕ) +
            (visChildren NH X stE \ visChildren NH X stMid).card ≤
            (visChildren NH X stE \ visChildren NH X st).card := by
          have := Finset.card_union_of_disjoint hdisj_v; rw [hunion_v] at this; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
        have hcard_R : (((visChildren NH X stMid \ visChildren NH X st).card - 1 : ℕ) : ℝ) +
            ((visChildren NH X stE \ visChildren NH X stMid).card : ℝ) ≤
            ((visChildren NH X stE \ visChildren NH X st).card : ℝ) := by
          exact_mod_cast hcard_le
        have hnu_pos : 0 < NH.nu X := NH.nu_pos X hXI
        have hstStart_vis : visChildren NH X stStart = visChildren NH X st := rfl
        have hstStart_t : stStart.tourLen = tComp.val := rfl
        rw [hstStart_vis, hstStart_t] at hch_len
        cases prevRoot with
        | none =>
          have ht0 : tComp.val = st.tourLen := htComp_spec.1
          rw [ht0] at hch_len
          simp only [openWalkFDist]
          nlinarith
        | some rp =>
          have ht0 : tComp.val = st.tourLen + fDist NH rp rc := htComp_spec.1
          rw [ht0] at hch_len
          simp only [openWalkFDist]
          nlinarith
      · have hch_c := hchild.2.2.2.2.2.2.2.2.2.2
        have hrec_c := hrec.2.2.2.2.2.2
        have hsum_c : (∑ u ∈ visChildren NH X stMid \ visChildren NH X st, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length)) +
            (∑ u ∈ visChildren NH X stE \ visChildren NH X stMid, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length)) =
            ∑ u ∈ visChildren NH X stE \ visChildren NH X st, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) := by
          rw [← Finset.sum_union hdisj_v, hunion_v]
        have hstStart_vis : visChildren NH X stStart = visChildren NH X st := rfl
        rw [hstStart_vis] at hch_c
        have htc := htComp_spec.2
        change 1 + (1 + (1 + (tComp.cost +
          ((dfsChild NH fIdx (fRootDistSpec NH) outArr outLen arcStart fuel c rc (provStart c) stStart).cost +
            (dfsRootsLoop NH fIdx (fRootDistSpec NH) outArr outLen provRep provStart arcStart fuel rest (some rc) stMid).cost)))) ≤ _
        simp only [List.length_cons]
        first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])

/-- Specification of `runAllChildDFS` across all internal nodes `X` (Lemmas 4.4 & 4.5!). -/
private theorem runAllChildDFS_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (fIdx : TreeQueryIndex NH.F)
    (fPre : Fin D.N → Fin D.N)
    (hsub_int : ∀ z : Fin D.N, ∃ lo hi : ℕ, ∀ x : Fin D.N, NH.F.IsAncestor z x ↔ lo ≤ (fPre x).val ∧ (fPre x).val < hi)
    (sortedCh : Fin NH.K → List (Fin NH.K))
    (hsc_nd : ∀ X, (sortedCh X).Nodup)
    (hsc_mem : ∀ X c, c ∈ sortedCh X ↔ NH.forest.parent c = some X)
    (provRep : Fin NH.K → Fin D.N)
    (hsc_sort : ∀ X, (sortedCh X).Pairwise (fun c1 c2 => (fPre (provRep c1)).val ≤ (fPre (provRep c2)).val))
    (hprov_below : ∀ u, NH.forest.IsAncestor u (NH.leaf (provRep u)))
    (hprov_leaf : ∀ x, provRep (NH.leaf x) = x)
    (outLight : Fin NH.K → List (LightArcRec NH.K D.M))
    (hol_good : ∀ c a, a ∈ outLight c →
      NH.isInternal a.X = true ∧ NH.forest.parent a.c1 = some a.X ∧
      NH.forest.parent a.c2 = some a.X ∧ a.c1 ≠ a.c2 ∧ a.c1 = c ∧
      NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
      NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu a.X)
    (hol_complete : ∀ (X c1 c2 : Fin NH.K) (e : Fin D.M),
      NH.isInternal X = true →
      NH.forest.parent c1 = some X → NH.forest.parent c2 = some X → c1 ≠ c2 →
      NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
      NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) →
      D.len e < NH.nu X →
      ∃ a ∈ outLight c1, a.X = X ∧ a.c1 = c1 ∧ a.c2 = c2 ∧ a.e = e)
    (hol_sort : ∀ c, (outLight c).Pairwise (fun a1 a2 => (fPre (D.src a1.e)).val ≤ (fPre (D.src a2.e)).val))
    (outArr : Fin NH.K → ℕ → Option (LightArcRec NH.K D.M))
    (outLen : Fin NH.K → ℕ)
    (houtArr : ∀ c j (hj : j < (outLight c).length), outArr c j = some ((outLight c)[j]'hj))
    (houtLen : ∀ c, outLen c = (outLight c).length)
    (provStart : Fin NH.K → ℕ)
    (hprovStart : ∀ c, provStart c = cyclicStartSpec NH fPre (outLight c) (fPre (provRep c)).val)
    (arcStart : Fin D.M → ℕ)
    (harcStart : ∀ c a, a ∈ outLight c →
      arcStart a.e = cyclicStartSpec NH fPre (outLight a.c2) (fPre (D.dst a.e)).val) :
    let res := (runAllChildDFS NH fIdx (fRootDistSpec NH) sortedCh provRep outArr outLen provStart arcStart).val
    let chOrd := res.1; let rep := res.2.1; let gap := res.2.2
    (∀ X, (chOrd X).Nodup) ∧
    (∀ X c, c ∈ chOrd X ↔ NH.forest.parent c = some X) ∧
    (∀ (X c1 c2 : Fin NH.K) (e : Fin D.M),
      NH.isInternal X = true →
      NH.forest.parent c1 = some X → NH.forest.parent c2 = some X → c1 ≠ c2 →
      NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
      NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) →
      D.len e < NH.nu X →
      (chOrd X).idxOf c1 < (chOrd X).idxOf c2) ∧
    (∀ c, NH.forest.IsAncestor c (NH.leaf (rep c))) ∧
    (∀ x, rep (NH.leaf x) = x) ∧
    (∀ X t, 0 ≤ gap X t) ∧
    (∀ (X : Fin NH.K) (t : ℕ) (ht : t + 1 < (chOrd X).length),
      let c1 := (chOrd X)[t]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])); let c2 := (chOrd X)[t + 1]'ht
      phys.dist (D.proj (rep c1)) (D.proj (rep c2)) ≤ (gap X t : WithTop ℝ) ∧
      phys.dist (D.proj (rep c2)) (D.proj (rep c1)) ≤ (gap X t : WithTop ℝ)) ∧
    (∀ (X : Fin NH.K), NH.isInternal X = true →
      (∑ t ∈ Finset.range ((chOrd X).length - 1), gap X t) ≤
        2 * (∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), NH.S c) +
        2 * ((chOrd X).length : ℝ) * NH.nu X + 2 * NH.S X) ∧
    (runAllChildDFS NH fIdx (fRootDistSpec NH) sortedCh provRep outArr outLen provStart arcStart).cost ≤
      8 * NH.K + 1 + 70 * treeQueryOverhead * (∑ X : Fin NH.K, (sortedCh X).length) + 35 * treeQueryOverhead * (∑ c : Fin NH.K, (outLight c).length) := by
  have hκpos := treeQueryOverhead_pos
  let Acc := (Fin NH.K → Bool) × (Fin NH.K → Fin D.N) × (Fin NH.K → ℝ) ×
      (Fin NH.K → List (Fin NH.K)) × (Fin NH.K → ℕ → ℝ)
  let step : Acc → Fin NH.K → Comp Acc := fun acc X =>
    if NH.isInternal X then
      let st0 : DFSState NH.K D.N :=
        { visited := acc.1, finished := [], rep := acc.2.1, mark := acc.2.2.1, tourLen := 0, curPos := none }
      Comp.bind
        (dfsRootsLoop NH fIdx (fRootDistSpec NH) outArr outLen provRep provStart arcStart
          (sortedCh X).length (sortedCh X) none st0) fun stF =>
      Comp.bind (computeNodeGaps stF.mark 0 stF.finished (fun _ => 0)) fun gX =>
        Comp.emitN .arrayWrite 2
          (stF.visited, stF.rep, stF.mark,
           Function.update acc.2.2.2.1 X stF.finished,
           Function.update acc.2.2.2.2 X gX)
    else Comp.emit .arrayRead acc
  -- Prove per-node invariant over a list `Xs` of distinct nodes!
  let GoodX (acc : Acc) (X : Fin NH.K) : Prop :=
    (acc.2.2.2.1 X).Nodup ∧
    (∀ c, c ∈ acc.2.2.2.1 X ↔ NH.forest.parent c = some X) ∧
    (∀ c1 c2 e, NH.isInternal X = true → NH.forest.parent c1 = some X → NH.forest.parent c2 = some X →
      c1 ≠ c2 → NH.forest.IsAncestor c1 (NH.leaf (D.src e)) → NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) →
      D.len e < NH.nu X → (acc.2.2.2.1 X).idxOf c1 < (acc.2.2.2.1 X).idxOf c2) ∧
    (∀ t, 0 ≤ acc.2.2.2.2 X t) ∧
    (∀ t (ht : t + 1 < (acc.2.2.2.1 X).length),
      let c1 := (acc.2.2.2.1 X)[t]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])); let c2 := (acc.2.2.2.1 X)[t + 1]'ht
      phys.dist (D.proj (acc.2.1 c1)) (D.proj (acc.2.1 c2)) ≤ (acc.2.2.2.2 X t : WithTop ℝ) ∧
      phys.dist (D.proj (acc.2.1 c2)) (D.proj (acc.2.1 c1)) ≤ (acc.2.2.2.2 X t : WithTop ℝ)) ∧
    (NH.isInternal X = true →
      (∑ t ∈ Finset.range ((acc.2.2.2.1 X).length - 1), acc.2.2.2.2 X t) ≤
        2 * (∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), NH.S c) +
        2 * ((acc.2.2.2.1 X).length : ℝ) * NH.nu X + 2 * NH.S X)
  have hfold : ∀ (Xs : List (Fin NH.K)) (acc : Acc),
      Xs.Nodup →
      (∀ X ∈ Xs, ∀ c, NH.forest.parent c = some X → acc.1 c = false) →
      (∀ X ∈ Xs, acc.2.2.2.1 X = [] ∧ ∀ t, acc.2.2.2.2 X t = 0) →
      (∀ u, NH.forest.IsAncestor u (NH.leaf (acc.2.1 u))) →
      (∀ x, acc.2.1 (NH.leaf x) = x) →
      (∀ X ∉ Xs, GoodX acc X) →
      let out := (Comp.foldlM step acc Xs).val
      (∀ X, GoodX out X) ∧
      (∀ u, NH.forest.IsAncestor u (NH.leaf (out.2.1 u))) ∧
      (∀ x, out.2.1 (NH.leaf x) = x) ∧
      (Comp.foldlM step acc Xs).cost ≤
        (Xs.map fun X => 8 + 70 * treeQueryOverhead * (sortedCh X).length +
          35 * treeQueryOverhead * ((sortedCh X).map fun c => (outLight c).length).sum).sum + 1 := by
    intro Xs
    induction Xs with
    | nil =>
      intro acc _ _ _ hrb hrl hg
      rw [Fold.nil_val]
      exact ⟨fun X => hg X (by simp), hrb, hrl, by simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost]⟩
    | cons X rest ih =>
      intro acc hnd hunv hzero hrb hrl hg
      obtain ⟨hX_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.bind_cost', List.map_cons, List.sum_cons]
      by_cases hXI : NH.isInternal X = true
      · -- Internal node `X`: apply `dfsRootsLoop_spec` and `computeNodeGaps_spec`!
        let st0 : DFSState NH.K D.N :=
          { visited := acc.1, finished := [], rep := acc.2.1, mark := acc.2.2.1, tourLen := 0, curPos := none }
        have hch_unv : ∀ c, NH.forest.parent c = some X → st0.visited c = false :=
          hunv X (List.mem_cons_self ..)
        have hvis0_empty : visChildren NH X st0 = ∅ := by
          ext c; simp [visChildren]; intro hp; rw [hch_unv c hp]
        have hunv0_card : (unvisChildren NH X st0).card = (sortedCh X).length := by
          rw [← List.toFinset_card_of_nodup (hsc_nd X)]
          congr 1; ext c
          simp only [unvisChildren, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hsc_mem]
          exact ⟨fun h => h.1, fun hp => ⟨hp, hch_unv c hp⟩⟩
        have hinv0 : DFSInv NH X outLight st0 none :=
          { fin_nodup := List.nodup_nil
            fin_child := fun _ h => by cases h
            vis_rank_or_fin := fun u hpu hvu _ => by rw [hch_unv u hpu] at hvu; exact Bool.noConfusion hvu
            rep_below := fun u hpu hvu => by rw [hch_unv u hpu] at hvu; exact Bool.noConfusion hvu
            mark_bounds := fun _ h => by cases h
            tourLen_nonneg := le_refl 0
            cur_dist := fun _ _ _ h => by cases h
            adj_gaps := fun _ ht => by cases ht
            topo_fin := fun _ h => by cases h }
        have hol_goodX : ∀ c a, a ∈ outLight c → NH.forest.parent c = some X →
            a.X = X ∧ a.c1 = c ∧ NH.forest.parent a.c2 = some X ∧ a.c1 ≠ a.c2 ∧
            NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
            NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu X := by
          intro c a ha hpc
          have hg0 := hol_good c a ha
          have hXeq : a.X = X := by
            have := hg0.2.1; rw [hg0.2.2.2.2.1, hpc] at this; exact Option.some.inj this.symm
          subst hXeq
          exact ⟨rfl, hg0.2.2.2.2.1, hg0.2.2.1, hg0.2.2.2.1, hg0.2.2.2.2.2.1, hg0.2.2.2.2.2.2.1, hg0.2.2.2.2.2.2.2⟩
        have hloop := dfsRootsLoop_spec NH fIdx fPre hsub_int X hXI outLight hol_goodX hol_sort
          outArr outLen houtArr houtLen provRep hprov_below provStart hprovStart arcStart
          (fun c a ha _ => harcStart c a ha) (sortedCh X).length (sortedCh X) none st0
          (fun c hc => (hsc_mem X c).mp hc) (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])) hinv0 (fun _ => rfl) (fun _ h => by cases h)
        set stF := (dfsRootsLoop NH fIdx (fRootDistSpec NH) outArr outLen provRep provStart arcStart
          (sortedCh X).length (sortedCh X) none st0).val
        have hgap_s := computeNodeGaps_spec stF.mark 0 stF.finished (fun _ => 0)
        set gX := (computeNodeGaps stF.mark 0 stF.finished (fun _ => 0)).val
        have hacc1_eq : (step acc X).val =
            (stF.visited, stF.rep, stF.mark,
             Function.update acc.2.2.2.1 X stF.finished,
             Function.update acc.2.2.2.2 X gX) := by
          simp only [step, hXI, ↓reduceIte, Comp.bind_val', Comp.emitN_val, st0, stF, gX]
        have hstep_cost : (step acc X).cost ≤
            3 + 70 * treeQueryOverhead * (sortedCh X).length + 35 * treeQueryOverhead * ((sortedCh X).map fun c => (outLight c).length).sum := by
          have hfin_len : stF.finished.length = (sortedCh X).length := by
            have hperm : stF.finished.Perm (sortedCh X) := by
              rw [List.perm_ext_iff_of_nodup hloop.1.fin_nodup (hsc_nd X)]
              intro c; constructor
              · intro hc; exact (hsc_mem X c).mpr (hloop.1.fin_child c hc).1
              · intro hc; exact hloop.2.2.1 c hc
            exact hperm.length_eq
          have hvis_sub : visChildren NH X stF \ visChildren NH X st0 ⊆ (sortedCh X).toFinset := by
            intro c hc; rw [List.mem_toFinset, hsc_mem]
            exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2.1
          have hsum_le : (∑ u ∈ visChildren NH X stF \ visChildren NH X st0, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length)) ≤
              ∑ u ∈ (sortedCh X).toFinset, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) :=
            Finset.sum_le_sum_of_subset hvis_sub
          have hsum_list : ∑ u ∈ (sortedCh X).toFinset, (35 * treeQueryOverhead + 35 * treeQueryOverhead * (outLight u).length) =
              35 * treeQueryOverhead * (sortedCh X).length + 35 * treeQueryOverhead * ((sortedCh X).map fun c => (outLight c).length).sum := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup (hsc_nd X),
              ← Finset.mul_sum]
            have h1 : ∀ (ls : List (Fin NH.K)), ls.Nodup → (ls.map fun c => (outLight c).length).sum =
                ∑ u ∈ ls.toFinset, (outLight u).length := by
              intro ls; induction ls with
              | nil => intro _; simp
              | cons a tl iht =>
                intro hnd'; obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd'
                rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                  Finset.sum_insert (List.mem_toFinset.not.mpr ha), iht htl]
            rw [h1 (sortedCh X) (hsc_nd X)]
            ring
          have hc_loop := hloop.2.2.2.2.2.2
          have hc_gap := hgap_s.2.2
          have hcost_eq : (step acc X).cost =
              (dfsRootsLoop NH fIdx (fRootDistSpec NH) outArr outLen provRep provStart arcStart
                (sortedCh X).length (sortedCh X) none st0).cost +
              ((computeNodeGaps stF.mark 0 stF.finished (fun _ => 0)).cost + 2) := by
            simp only [step, hXI, ↓reduceIte, Comp.bind_val', Comp.bind_cost', Comp.emitN_cost, st0, stF]
          first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
        -- Verify all preconditions of `ih` on `(step acc X).val`!
        have hfin_mem_X : ∀ c, c ∈ stF.finished ↔ NH.forest.parent c = some X := fun c =>
          ⟨fun hc => (hloop.1.fin_child c hc).1, fun hp => hloop.2.2.1 c ((hsc_mem X c).mpr hp)⟩
        have hrb1 : ∀ u, NH.forest.IsAncestor u (NH.leaf ((step acc X).val.2.1 u)) := by
          rw [hacc1_eq]; dsimp only; intro u
          by_cases hp : NH.forest.parent u = some X
          · have hv : stF.visited u = true := (hloop.1.fin_child u ((hfin_mem_X u).mpr hp)).2
            exact hloop.1.rep_below u hp hv
          · rw [(hloop.2.2.2.2.1 u hp).2.1]; exact hrb u
        have hrl1 : ∀ x, (step acc X).val.2.1 (NH.leaf x) = x := by
          rw [hacc1_eq]; dsimp only; intro x
          by_cases hp : NH.forest.parent (NH.leaf x) = some X
          · have hv : stF.visited (NH.leaf x) = true := (hloop.1.fin_child _ ((hfin_mem_X _).mpr hp)).2
            have ha := hloop.1.rep_below (NH.leaf x) hp hv
            -- Any state `y` with `IsAncestor (leaf x) (leaf y)` satisfies `y = x`!
            have hyeq : stF.rep (NH.leaf x) = x := by
              by_contra hne
              have hne_l : NH.leaf (stF.rep (NH.leaf x)) ≠ NH.leaf x := fun h => hne (NH.leaf_inj h)
              have hlt : NH.forest.depth (NH.leaf x) < NH.forest.depth (NH.leaf (stF.rep (NH.leaf x))) := by
                rcases lt_or_eq_of_le ha.1 with h | h
                · exact h
                · exfalso; apply hne_l; have := ha.2; rw [h, NH.forest.ancestorAt_depth] at this; exact this
              set w := NH.forest.ancestorAt (NH.leaf (stF.rep (NH.leaf x))) (NH.forest.depth (NH.leaf x) + 1)
              have hdw : NH.forest.depth w = NH.forest.depth (NH.leaf x) + 1 := NH.forest.depth_ancestorAt (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
              have haw : NH.forest.IsAncestor w (NH.leaf (stF.rep (NH.leaf x))) := NH.forest.isAncestor_ancestorAt (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
              cases hpw : NH.forest.parent w with
              | none => have := NH.forest.depth_root w hpw; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
              | some p =>
                have hdp := NH.forest.depth_parent w p hpw
                have hpeq := NH.forest.isAncestor_of_eq_depth
                  (NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hpw) haw) ha (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
                exact NH.leaf_is_leaf x w (hpeq ▸ hpw)
            exact hyeq
          · rw [(hloop.2.2.2.2.1 _ hp).2.1]; exact hrl x
        have hunv1 : ∀ Y ∈ rest, ∀ c, NH.forest.parent c = some Y → (step acc X).val.1 c = false := by
          rw [hacc1_eq]; dsimp only; intro Y hY c hpc
          have hYX : Y ≠ X := fun h => hX_not (h ▸ hY)
          have hneX : NH.forest.parent c ≠ some X := by rw [hpc]; intro h; exact hYX (Option.some.inj h)
          rw [(hloop.2.2.2.2.1 c hneX).1]
          exact hunv Y (List.mem_cons_of_mem _ hY) c hpc
        have hgood1 : ∀ Y ∉ rest, GoodX (step acc X).val Y := by
          rw [hacc1_eq]; dsimp only [GoodX]; intro Y hY
          by_cases hYX : Y = X
          · subst Y
            simp only [Function.update_self]
            refine ⟨hloop.1.fin_nodup, hfin_mem_X, ?_, ?_, ?_, ?_⟩
            · intro c1 c2 e _ hp1 hp2 hne ha1 ha2 hlt
              obtain ⟨a, ha, _, _, hc2, _⟩ := hol_complete X c1 c2 e hXI hp1 hp2 hne ha1 ha2 hlt
              have h := hloop.1.topo_fin c1 ((hfin_mem_X c1).mpr hp1) a ha
              rw [hc2] at h; exact h.2
            · intro t
              by_cases ht : t + 1 < stF.finished.length
              · have hgt := hgap_s.1 t ht; simp only [zero_add] at hgt; rw [hgt]
                linarith [(hloop.1.adj_gaps t ht).1]
              · -- `t` out of range: `computeNodeGaps` only updates indices `< stF.finished.length - 1`, else `0`!
                have h0_le : ∀ (t0 : ℕ) (ord : List (Fin NH.K)) (g : ℕ → ℝ),
                    (∀ j, 0 ≤ g j) →
                    (∀ (j : ℕ) (hj : j + 1 < ord.length), stF.mark (ord[j + 1]'hj) ≤ stF.mark (ord[j]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])))) →
                    ∀ k, 0 ≤ (computeNodeGaps stF.mark t0 ord g).val k := by
                  intro t0 ord
                  induction ord generalizing t0 with
                  | nil => intro g hg _ k; exact hg k
                  | cons a tl ihg =>
                    cases tl with
                    | nil => intro g hg _ k; exact hg k
                    | cons b tl2 =>
                      intro g hg hmono k
                      have hdiff : (Comp.signedAdd (stF.mark a, stF.mark b) (0, 0)).val.val = stF.mark a - stF.mark b := by
                        rw [Comp.signedAdd_val]; simp [Comp.SignedReal.val]
                      simp only [computeNodeGaps, Comp.bind_val', Comp.emit_val, hdiff]
                      apply ihg (t0 + 1)
                      · intro j; by_cases hjt : j = t0
                        · subst hjt; rw [Function.update_self]
                          have h0 := hmono 0 (by simp)
                          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
                          linarith
                        · rw [Function.update_of_ne hjt]; exact hg j
                      · intro j hj; exact hmono (j + 1) (by simp at hj ⊢; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
                exact h0_le 0 stF.finished (fun _ => 0) (fun _ => le_refl 0)
                  (fun j hj => (hloop.1.adj_gaps j hj).1) t
            · intro t ht
              have hgt := hgap_s.1 t ht; simp only [zero_add] at hgt; rw [hgt]
              have hadj := (hloop.1.adj_gaps t ht).2
              exact ⟨hadj, by rw [phys.dist_comm]; exact hadj⟩
            · intro _
              -- Telescoping sum of `gap X t` is `≤ stF.tourLen`!
              have htele : (∑ t ∈ Finset.range (stF.finished.length - 1), gX t) ≤ stF.tourLen := by
                cases hord : stF.finished with
                | nil => simp [hloop.1.tourLen_nonneg]
                | cons c0 tl =>
                  have hsum_tele : ∀ (ls : List (Fin NH.K)) (a : Fin NH.K),
                      (∑ t : Fin ls.length,
                        (stF.mark ((a :: ls)[t.val]'(Nat.lt_succ_of_lt t.isLt)) -
                         stF.mark ((a :: ls)[t.val + 1]'(Nat.succ_lt_succ t.isLt)))) =
                      stF.mark a - stF.mark ((a :: ls)[ls.length]'(by simp)) := by
                    intro ls
                    induction ls with
                    | nil => intro a; simp
                    | cons b rest ihr =>
                      intro a
                      have hsum1 : (∑ t : Fin (b :: rest).length,
                          (stF.mark ((a :: b :: rest)[t.val]'(Nat.lt_succ_of_lt t.isLt)) -
                           stF.mark ((a :: b :: rest)[t.val + 1]'(Nat.succ_lt_succ t.isLt)))) =
                          (stF.mark ((a :: b :: rest)[0]'(by simp)) - stF.mark ((a :: b :: rest)[1]'(by simp))) +
                          (∑ t : Fin rest.length,
                            (stF.mark ((a :: b :: rest)[t.val + 1]'(Nat.lt_succ_of_lt (Nat.succ_lt_succ t.isLt))) -
                             stF.mark ((a :: b :: rest)[t.val + 2]'(Nat.succ_lt_succ (Nat.succ_lt_succ t.isLt))))) :=
                        Fin.sum_univ_succ (n := rest.length) (fun t : Fin (rest.length + 1) =>
                          stF.mark ((a :: b :: rest)[t.val]'(Nat.lt_succ_of_lt t.isLt)) -
                          stF.mark ((a :: b :: rest)[t.val + 1]'(Nat.succ_lt_succ t.isLt)))
                      rw [hsum1]
                      have h := ihr b
                      simp only [List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ] at h ⊢
                      linarith
                  have hrew : (∑ t ∈ Finset.range ((c0 :: tl).length - 1), gX t) =
                      ∑ t : Fin tl.length,
                        (stF.mark ((c0 :: tl)[t.val]'(Nat.lt_succ_of_lt t.isLt)) -
                         stF.mark ((c0 :: tl)[t.val + 1]'(Nat.succ_lt_succ t.isLt))) := by
                    simp only [List.length_cons, Nat.add_sub_cancel]
                    rw [← Fin.sum_univ_eq_sum_range]
                    apply Finset.sum_congr rfl
                    intro t _
                    have hlt : t.val + 1 < stF.finished.length := by rw [hord]; simp [t.isLt]
                    have hgt := hgap_s.1 t.val hlt; simp only [zero_add] at hgt
                    rw [hgt]; simp [hord]
                  rw [hrew, hsum_tele tl c0]
                  have h1 := (hloop.1.mark_bounds c0 (by rw [hord]; exact List.mem_cons_self ..)).2
                  have h2 := (hloop.1.mark_bounds ((c0 :: tl)[tl.length]'(by simp))
                    (by rw [hord]; exact List.getElem_mem _)).1
                  linarith
              -- Bound `stF.tourLen` using `hloop.2.2.2.2.2.1` + `fDist_sorted_cycle_le_two_sum`!
              obtain ⟨roots, hroots_sub, htour_le⟩ := hloop.2.2.2.2.2.1
              have hopen_le : openWalkFDist NH none roots ≤ 2 * NH.S X := by
                cases roots with
                | nil => simp [openWalkFDist]; linarith [NH.S_nonneg X]
                | cons r0 rs =>
                  refine (openWalkFDist_le_closed NH r0 rs).trans ?_
                  rw [closedWalkFDist_eq_cycle_sum NH r0 rs]
                  obtain ⟨rX, _, hrX_root, hrX_closed, hrX_sum⟩ := NH.fSubtree_spec X
                  set TX := Finset.univ.filter (fun x : Fin D.N => NH.forest.IsAncestor X (NH.leaf x))
                  have hsort_roots : (r0 :: rs).Pairwise (fun u v => (fPre u).val ≤ (fPre v).val) :=
                    ((List.pairwise_map (R := fun u v => (fPre u).val ≤ (fPre v).val) (f := provRep)).mpr (hsc_sort X)).sublist hroots_sub
                  have hmem_roots : ∀ x ∈ r0 :: rs, x ∈ TX := by
                    intro x hx
                    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hroots_sub.subset hx)
                    have hpc := (hsc_mem X c).mp hc
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hpc) (hprov_below c)⟩
                  have hbound := fDist_sorted_cycle_le_two_sum NH (fun x => (fPre x).val) hsub_int
                    TX rX (fun x hx => hrX_root x (Finset.mem_filter.mp hx).2)
                    (fun x hx hne p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrX_closed x p (Finset.mem_filter.mp hx).2 hne hp⟩)
                    (r0 :: rs) (by simp) hmem_roots hsort_roots
                  refine hbound.trans ?_
                  have herase : TX.erase rX = Finset.univ.filter (fun z : Fin D.N => NH.forest.IsAncestor X (NH.leaf z) ∧ z ≠ rX) := by
                    ext z; simp only [TX, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
                  rw [herase]; linarith
              have hvis_eq_ch : visChildren NH X stF \ visChildren NH X st0 =
                  Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X) := by
                rw [hvis0_empty, Finset.sdiff_empty]
                ext c; simp only [visChildren, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.1, fun hp => ⟨hp, (hloop.1.fin_child c ((hfin_mem_X c).mpr hp)).2⟩⟩
              have hcard_eq : (visChildren NH X stF \ visChildren NH X st0).card = stF.finished.length := by
                rw [hvis_eq_ch, ← List.toFinset_card_of_nodup hloop.1.fin_nodup]
                congr 1; ext c; simp [hfin_mem_X]
              have hst0_t : st0.tourLen = 0 := rfl
              rw [hst0_t, sub_zero, hvis_eq_ch] at htour_le
              rw [← hvis_eq_ch, hcard_eq] at htour_le
              rw [hvis_eq_ch] at htour_le
              rw [Finset.mul_sum]
              linarith
          · -- `Y ≠ X`: `GoodX` is untouched because `stF.rep` agrees with `acc.2.1` on all children of `Y`!
            have hY_not : Y ∉ X :: rest := fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hYX rfl; exact hY hr
            have hgY := hg Y hY_not
            simp only [Function.update_of_ne hYX]
            refine ⟨hgY.1, hgY.2.1, hgY.2.2.1, hgY.2.2.2.1, ?_, hgY.2.2.2.2.2⟩
            intro t ht
            have hc1_p : NH.forest.parent ((acc.2.2.2.1 Y)[t]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))) = some Y := (hgY.2.1 _).mp (List.getElem_mem _)
            have hc2_p : NH.forest.parent ((acc.2.2.2.1 Y)[t + 1]'ht) = some Y := (hgY.2.1 _).mp (List.getElem_mem _)
            have hne1 : NH.forest.parent ((acc.2.2.2.1 Y)[t]'(by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))) ≠ some X := by rw [hc1_p]; intro h; exact hYX (Option.some.inj h)
            have hne2 : NH.forest.parent ((acc.2.2.2.1 Y)[t + 1]'ht) ≠ some X := by rw [hc2_p]; intro h; exact hYX (Option.some.inj h)
            rw [(hloop.2.2.2.2.1 _ hne1).2.1, (hloop.2.2.2.2.1 _ hne2).2.1]
            exact hgY.2.2.2.2.1 t ht
        have hzero1 : ∀ Y ∈ rest, (step acc X).val.2.2.2.1 Y = [] ∧ ∀ t, (step acc X).val.2.2.2.2 Y t = 0 := by
          rw [hacc1_eq]; intro Y hY
          have hYX : Y ≠ X := fun h => hX_not (h ▸ hY)
          simp only [Function.update_of_ne hYX]
          exact hzero Y (List.mem_cons_of_mem _ hY)
        have hrec := ih (step acc X).val hrest_nd hunv1 hzero1 hrb1 hrl1 hgood1
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by have := hrec.2.2.2; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])⟩
      · -- Leaf `X`: `step acc X` is a 1-op no-op and `X` has no children!
        have hXF : NH.isInternal X = false := Bool.eq_false_iff.mpr hXI
        have hstep_val : (step acc X).val = acc := by simp [step, hXF]
        have hstep_c : (step acc X).cost = 1 := by simp [step, hXF]
        have hno_ch : ∀ c, NH.forest.parent c ≠ some X := fun c hp => by
          have := NH.isInternal_of_parent hp; rw [hXF] at this; exact Bool.noConfusion this
        have hgood1 : ∀ Y ∉ rest, GoodX acc Y := by
          intro Y hY
          by_cases hYX : Y = X
          · subst hYX
            obtain ⟨hnil, hg0⟩ := hzero Y (List.mem_cons_self ..)
            refine ⟨by rw [hnil]; exact List.nodup_nil,
              fun c => by rw [hnil]; simp [hno_ch c],
              fun _ _ _ hI => absurd hI hXI,
              fun t => by rw [hg0 t],
              (fun t ht => by rw [hnil] at ht; cases ht),
              fun hI => absurd hI hXI⟩
          · exact hg Y (fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hYX rfl; exact hY hr)
        rw [hstep_val, hstep_c]
        have hrec := ih acc hrest_nd
          (fun Y hY => hunv Y (List.mem_cons_of_mem _ hY))
          (fun Y hY => hzero Y (List.mem_cons_of_mem _ hY))
          hrb hrl hgood1
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by have := hrec.2.2.2; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])⟩
  have hall := hfold (List.finRange NH.K) (fun _ => false, provRep, fun _ => 0, fun _ => [], fun _ _ => 0)
    (List.nodup_finRange NH.K) (fun _ _ _ _ => rfl) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    hprov_below hprov_leaf (fun X hX => absurd (List.mem_finRange X) hX)
  unfold runAllChildDFS
  simp only [Comp.bind_val', Comp.bind_cost', Comp.pure_val, Comp.pure_cost, add_zero]
  refine ⟨fun X => (hall.1 X).1, fun X => (hall.1 X).2.1, fun X => (hall.1 X).2.2.1,
    hall.2.1, hall.2.2.1, fun X => (hall.1 X).2.2.2.1, fun X => (hall.1 X).2.2.2.2.1,
    fun X => (hall.1 X).2.2.2.2.2, ?_⟩
  refine hall.2.2.2.trans ?_
  -- Sum over `List.finRange NH.K` equals `8 * NH.K + 1 + 70 * treeQueryOverhead * ∑ X, (sortedCh X).length + 35 * ∑ c, (outLight c).length`!
  have hsum_fin : ∀ (f : Fin NH.K → ℕ), ((List.finRange NH.K).map f).sum = ∑ X : Fin NH.K, f X := by
    intro f
    have hfin : (List.finRange NH.K).toFinset = Finset.univ := by ext x; simp [List.mem_finRange]
    rw [← hfin]
    have h1 : ∀ (ls : List (Fin NH.K)), ls.Nodup → (ls.map f).sum = ∑ X ∈ ls.toFinset, f X := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl iht =>
        intro hnd'; obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd'
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.mpr ha), iht htl]
    exact h1 (List.finRange NH.K) (List.nodup_finRange NH.K)
  rw [hsum_fin]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum]
  have hsum_ol : (∑ X : Fin NH.K, ((sortedCh X).map fun c => (outLight c).length).sum) ≤
      ∑ c : Fin NH.K, (outLight c).length := by
    have hcard_X : ∀ X : Fin NH.K, ((sortedCh X).map fun c => (outLight c).length).sum =
        ∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), (outLight c).length := by
      intro X
      have h1 : ∀ (ls : List (Fin NH.K)), ls.Nodup → (ls.map fun c => (outLight c).length).sum =
          ∑ c ∈ ls.toFinset, (outLight c).length := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons a tl iht =>
          intro hnd'; obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd'
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (List.mem_toFinset.not.mpr ha), iht htl]
      rw [h1 (sortedCh X) (hsc_nd X)]
      congr 1; ext c; simp [hsc_mem]
    simp_rw [hcard_X]
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin NH.K)) : Set (Fin NH.K))
        (fun X => Finset.univ.filter fun c : Fin NH.K => NH.forest.parent c = some X) := by
      intro X1 _ X2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact hne (Option.some.inj h2.2)
    rw [← Finset.sum_biUnion hpair]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])

/-- **Lemma 4.5 (`lem:gaps`) Algebraic Bound**: summing per-node tour bounds divided by `nu X`
gives `≤ 28 * NH.c0 * D.N`. -/
private theorem sum_gaps_div_nu_bound {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D)
    (childOrder : Fin NH.K → List (Fin NH.K))
    (hco_nd : ∀ X, (childOrder X).Nodup)
    (hco_mem : ∀ X c, c ∈ childOrder X ↔ NH.forest.parent c = some X)
    (gap : Fin NH.K → ℕ → ℝ)
    (htour : ∀ X, NH.isInternal X = true →
      (∑ t ∈ Finset.range ((childOrder X).length - 1), gap X t) ≤
        2 * (∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), NH.S c) +
        2 * ((childOrder X).length : ℝ) * NH.nu X + 2 * NH.S X) :
    (∑ X ∈ Finset.univ.filter (fun X : Fin NH.K => NH.isInternal X = true),
      (∑ t ∈ Finset.range ((childOrder X).length - 1), gap X t) / NH.nu X) ≤
    28 * NH.c0 * (D.N : ℝ) := by
  set ints := Finset.univ.filter (fun X : Fin NH.K => NH.isInternal X = true)
  -- Per internal `X`, divide `htour X` by `NH.nu X > 0`:
  have hper : ∀ X ∈ ints,
      (∑ t ∈ Finset.range ((childOrder X).length - 1), gap X t) / NH.nu X ≤
        (∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X ∧ NH.isInternal c = true),
          NH.S c / NH.nu c) +
        2 * ((childOrder X).length : ℝ) + 2 * (NH.S X / NH.nu X) := by
    intro X hX
    have hXI : NH.isInternal X = true := (Finset.mem_filter.mp hX).2
    have hnuX : 0 < NH.nu X := NH.nu_pos X hXI
    have h1 := div_le_div_of_nonneg_right (htour X hXI) (le_of_lt hnuX)
    -- Bound `2 * (∑ c child of X, S c) / nu X ≤ ∑ c internal child of X, S c / nu c`
    have hch_bound : (2 * ∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), NH.S c) / NH.nu X ≤
        ∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X ∧ NH.isInternal c = true),
          NH.S c / NH.nu c := by
      rw [Finset.mul_sum, Finset.sum_div]
      have hsplit : (∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), 2 * NH.S c / NH.nu X) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X ∧ NH.isInternal c = true),
            2 * NH.S c / NH.nu X := by
        symm
        apply Finset.sum_subset
        · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc.1
        · intro c hc hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hnot
          have hF : ¬ (NH.isInternal c = true) := fun hI => hnot ⟨hc, hI⟩
          rw [NH.isInternal_iff] at hF; push Not at hF
          obtain ⟨x, rfl⟩ := hF
          rw [NH.S_leaf x]; simp
      rw [hsplit]
      apply Finset.sum_le_sum
      intro c hc
      have ⟨hpc, hcI⟩ := (Finset.mem_filter.mp hc).2
      have hdoub : 2 * NH.nu c ≤ NH.nu X := NH.parent_nu_ge_two_mul c X hcI hpc
      have hnuc : 0 < NH.nu c := NH.nu_pos c hcI
      have hSc : 0 ≤ NH.S c := NH.S_nonneg c
      rw [div_le_div_iff₀ hnuX hnuc]
      nlinarith
    have hdiv_simp : (2 * (∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), NH.S c) +
        2 * ((childOrder X).length : ℝ) * NH.nu X + 2 * NH.S X) / NH.nu X =
        (2 * ∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X), NH.S c) / NH.nu X +
        2 * ((childOrder X).length : ℝ) + 2 * (NH.S X / NH.nu X) := by
      field_simp [ne_of_gt hnuX]
    rw [hdiv_simp] at h1
    linarith
  have hsum1 := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  -- Term 1: `∑ X ∈ ints, ∑ c (parent c = X ∧ internal c), S c / nu c ≤ ∑ c ∈ ints, S c / nu c ≤ 8 * c0 * N`
  have ht1 : (∑ X ∈ ints, ∑ c ∈ Finset.univ.filter (fun c : Fin NH.K => NH.forest.parent c = some X ∧ NH.isInternal c = true),
      NH.S c / NH.nu c) ≤ 8 * NH.c0 * (D.N : ℝ) := by
    have hpair : Set.PairwiseDisjoint (ints : Set (Fin NH.K))
        (fun X => Finset.univ.filter fun c : Fin NH.K => NH.forest.parent c = some X ∧ NH.isInternal c = true) := by
      intro X1 _ X2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
      have hp1 := (Finset.mem_filter.mp h1).2.1
      have hp2 := (Finset.mem_filter.mp h2).2.1
      rw [hp1] at hp2; exact hne (Option.some.inj hp2)
    rw [← Finset.sum_biUnion hpair]
    have hsub : ints.biUnion (fun X => Finset.univ.filter fun c : Fin NH.K =>
        NH.forest.parent c = some X ∧ NH.isInternal c = true) ⊆ ints := by
      intro c hc
      obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c hc _ => ?_)).trans NH.sum_S_div_nu_le
    have hcI := (Finset.mem_filter.mp hc).2
    exact div_nonneg (NH.S_nonneg c) (le_of_lt (NH.nu_pos c hcI))
  -- Term 2: `∑ X ∈ ints, (childOrder X).length ≤ NH.K ≤ 2 * D.N`
  have ht2 : (∑ X ∈ ints, ((childOrder X).length : ℝ)) ≤ 2 * (D.N : ℝ) := by
    have hnat : (∑ X ∈ ints, (childOrder X).length) ≤ 2 * D.N := by
      have hcard : ∀ X ∈ ints, (childOrder X).length =
          (Finset.univ.filter fun c : Fin NH.K => NH.forest.parent c = some X).card := by
        intro X _
        rw [← List.toFinset_card_of_nodup (hco_nd X)]
        congr 1; ext c; simp [hco_mem]
      rw [Finset.sum_congr rfl hcard]
      have hpair : Set.PairwiseDisjoint (ints : Set (Fin NH.K))
          (fun X => Finset.univ.filter fun c : Fin NH.K => NH.forest.parent c = some X) := by
        intro X1 _ X2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        rw [hp1] at hp2; exact hne (Option.some.inj hp2)
      rw [← Finset.card_biUnion hpair]
      calc _ ≤ (Finset.univ : Finset (Fin NH.K)).card := Finset.card_le_univ _
        _ = NH.K := by simp
        _ ≤ 2 * D.N := NH.K_le
    exact_mod_cast hnat
  -- Term 3: `∑ X ∈ ints, S X / nu X ≤ 8 * c0 * N`
  have ht3 : (∑ X ∈ ints, NH.S X / NH.nu X) ≤ 8 * NH.c0 * (D.N : ℝ) := NH.sum_S_div_nu_le
  have hc0 := NH.c0_ge_one
  have hN_nn : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ## Section 5: Hierarchy-Leaf DFS Layout (`leafPos`, `posLeaf`, `leafLo`, `leafHi`) -/

/-- Compute `(leafPos, posLeaf)` and leaf-interval bounds `(leafLo, leafHi)` in `O(K + N)` ops
from `hOrder := forestFullOrder NH.rootOrder childOrder`. -/
private def buildLeafLayout {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hN : 0 < D.N)
    (childOrder : Fin NH.K → List (Fin NH.K)) :
    Comp ((Fin D.N → Fin D.N) × (Fin D.N → Fin D.N) × (Fin NH.K → ℕ) × (Fin NH.K → ℕ)) :=
  -- Step 1: map every `u : Fin NH.K` to `some x` if `u = NH.leaf x`, else `none` (`O(N)` ops).
  Comp.bind
    (Comp.foldlM
      (fun (m : Fin NH.K → Option (Fin D.N)) (x : Fin D.N) =>
        Comp.emit .arrayWrite (Function.update m (NH.leaf x) (some x)))
      (fun _ => none) (List.finRange D.N)) fun leafOfNode =>
  -- Step 2: DFS preorder on `NH.forest` respecting `NH.rootOrder` and `childOrder` (`O(K)` ops).
  Comp.bind (forestDfsOrder NH.rootOrder childOrder) fun hOrder =>
  -- Step 3: Scan `hOrder` to assign consecutive leaf positions `0, 1, ..., D.N - 1` (`O(K)` ops).
  Comp.bind
    (Comp.foldlM
      (fun (st : ℕ × (Fin D.N → Fin D.N) × (Fin D.N → Fin D.N)) (u : Fin NH.K) =>
        match leafOfNode u with
        | none => Comp.emit .arrayRead st
        | some x =>
          if hlt : st.1 < D.N then
            let p : Fin D.N := ⟨st.1, hlt⟩
            Comp.emitN .arrayWrite 3 (st.1 + 1, Function.update st.2.1 x p, Function.update st.2.2 p x)
          else Comp.emit .arrayRead st)
      (0, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩) hOrder) fun posRes =>
  let leafPos := posRes.2.1
  let posLeaf := posRes.2.2
  -- Step 4: Bottom-up pass over `hOrder.reverse` computing `[leafLo u, leafHi u)` (`O(K)` ops).
  Comp.bind (reverseComp hOrder) fun revHOrder =>
  Comp.bind
    (Comp.foldlM
      (fun (st : (Fin NH.K → ℕ) × (Fin NH.K → ℕ)) (u : Fin NH.K) =>
        match leafOfNode u with
        | some x =>
          let p := (leafPos x).val
          Comp.emitN .arrayWrite 2 (Function.update st.1 u p, Function.update st.2 u (p + 1))
        | none =>
          match childOrder u with
          | [] => Comp.emit .arrayRead st
          | c0 :: cs =>
            let cLast := (c0 :: cs).getLast (List.cons_ne_nil c0 cs)
            Comp.emitN .arrayWrite 2 (Function.update st.1 u (st.1 c0), Function.update st.2 u (st.2 cLast)))
      (fun _ => 0, fun _ => 0) revHOrder) fun intRes =>
  Comp.pure (leafPos, posLeaf, intRes.1, intRes.2)

private theorem buildLeafLayout_spec {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hN : 0 < D.N)
    (childOrder : Fin NH.K → List (Fin NH.K))
    (hco_nd : ∀ X, (childOrder X).Nodup)
    (hco_mem : ∀ X c, c ∈ childOrder X ↔ NH.forest.parent c = some X) :
    let res := (buildLeafLayout NH hN childOrder).val
    let leafPos := res.1; let posLeaf := res.2.1; let leafLo := res.2.2.1; let leafHi := res.2.2.2
    (∀ p, leafPos (posLeaf p) = p) ∧
    (∀ x, posLeaf (leafPos x) = x) ∧
    (∀ u, leafLo u < leafHi u ∧ leafHi u ≤ D.N) ∧
    (∀ u (x : Fin D.N), NH.forest.IsAncestor u (NH.leaf x) ↔ leafLo u ≤ (leafPos x).val ∧ (leafPos x).val < leafHi u) ∧
    (∀ x, leafLo (NH.leaf x) = (leafPos x).val ∧ leafHi (NH.leaf x) = (leafPos x).val + 1) ∧
    (∀ (X : Fin NH.K), NH.isInternal X = true →
      ∀ (hpos : 0 < (childOrder X).length),
        leafLo X = leafLo ((childOrder X)[0]'hpos) ∧
        leafHi X = leafHi ((childOrder X)[(childOrder X).length - 1]'(by omega)) ∧
        ∀ (t : ℕ) (ht : t + 1 < (childOrder X).length),
          leafHi ((childOrder X)[t]'(by omega)) = leafLo ((childOrder X)[t + 1]'ht)) ∧
    (buildLeafLayout NH hN childOrder).cost ≤ 6 * D.N + 24 * NH.K + 4 := by
  -- Step 1 spec: `leafOfNode`
  set leafOfNode := (Comp.foldlM
    (fun (m : Fin NH.K → Option (Fin D.N)) (x : Fin D.N) =>
      Comp.emit .arrayWrite (Function.update m (NH.leaf x) (some x)))
    (fun _ => none) (List.finRange D.N)).val
  have hlon_spec : (∀ x : Fin D.N, leafOfNode (NH.leaf x) = some x) ∧
      (∀ u : Fin NH.K, NH.isInternal u = true → leafOfNode u = none) := by
    have hgen : ∀ (xs : List (Fin D.N)) (m : Fin NH.K → Option (Fin D.N)),
        xs.Nodup →
        (∀ x ∈ xs, (Comp.foldlM (fun f y => Comp.emit .arrayWrite (Function.update f (NH.leaf y) (some y))) m xs).val (NH.leaf x) = some x) ∧
        (∀ u, (∀ x ∈ xs, u ≠ NH.leaf x) →
          (Comp.foldlM (fun f y => Comp.emit .arrayWrite (Function.update f (NH.leaf y) (some y))) m xs).val u = m u) := by
      intro xs
      induction xs with
      | nil => intro m _; rw [Fold.nil_val]; exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
      | cons x rest ih =>
        intro m hnd
        obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        have hrec := ih (Function.update m (NH.leaf x) (some x)) hrest_nd
        simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val', Comp.emit_val]
        refine ⟨fun y hy => ?_, fun u hu => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hr
          · rw [hrec.2 (NH.leaf y) (fun z hz heq => hx_not (NH.leaf_inj heq ▸ hz)), Function.update_self]
          · exact hrec.1 y hr
        · rw [hrec.2 u (fun z hz => hu z (List.mem_cons_of_mem _ hz)),
            Function.update_of_ne (hu x (List.mem_cons_self ..))]
    have h := hgen (List.finRange D.N) (fun _ => none) (List.nodup_finRange D.N)
    refine ⟨fun x => h.1 x (List.mem_finRange x), fun u hu => h.2 u (fun x _ heq => ?_)⟩
    exact ((NH.isInternal_iff u).mp hu) ⟨x, heq.symm⟩
  -- Step 2 spec: `hOrder = forestFullOrder NH.rootOrder childOrder`
  have hfs := forestFullOrder_spec NH.forest NH.rootOrder childOrder
    NH.rootOrder_nodup NH.rootOrder_mem hco_nd hco_mem
  have hdf := forestDfsOrder_spec NH.rootOrder childOrder
  set hOrder := (forestDfsOrder NH.rootOrder childOrder).val
  have hhOrder_eq : hOrder = forestFullOrder NH.rootOrder childOrder := hdf.1
  have hhOrder_nd : hOrder.Nodup := hhOrder_eq ▸ hfs.1
  have hhOrder_perm : hOrder.Perm (List.finRange NH.K) := hhOrder_eq ▸ hfs.2.1
  -- Extract the exact list of leaves in `hOrder`: `leafSeq := hOrder.filterMap leafOfNode`
  let leafSeq : List (Fin D.N) := hOrder.filterMap leafOfNode
  have hleafSeq_nd : leafSeq.Nodup := by
    have hgen : ∀ (ls : List (Fin NH.K)), ls.Nodup → (ls.filterMap leafOfNode).Nodup := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons u rest ih =>
        intro hnd; obtain ⟨hu_not, hrest_nd⟩ := List.nodup_cons.mp hnd
        simp only [List.filterMap_cons]
        cases hlu : leafOfNode u with
        | none => exact ih hrest_nd
        | some x =>
          refine List.nodup_cons.mpr ⟨?_, ih hrest_nd⟩
          intro hm
          obtain ⟨v, hv_r, hlv⟩ := List.mem_filterMap.mp hm
          have huv : u = NH.leaf x := by
            by_cases hI : NH.isInternal u = true
            · rw [hlon_spec.2 u hI] at hlu; cases hlu
            · have hnot : ¬ (u ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff u).mpr h)
              push Not at hnot; obtain ⟨y, rfl⟩ := hnot
              rw [hlon_spec.1 y] at hlu; cases Option.some.inj hlu; rfl
          have hvv : v = NH.leaf x := by
            by_cases hI : NH.isInternal v = true
            · rw [hlon_spec.2 v hI] at hlv; cases hlv
            · have hnot : ¬ (v ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff v).mpr h)
              push Not at hnot; obtain ⟨y, rfl⟩ := hnot
              rw [hlon_spec.1 y] at hlv; cases Option.some.inj hlv; rfl
          exact hu_not (huv ▸ hvv ▸ hv_r)
    exact hgen hOrder hhOrder_nd
  have hleafSeq_mem : ∀ x : Fin D.N, x ∈ leafSeq := fun x =>
    List.mem_filterMap.mpr ⟨NH.leaf x, hhOrder_perm.mem_iff.mpr (List.mem_finRange _), hlon_spec.1 x⟩
  have hleafSeq_perm : leafSeq.Perm (List.finRange D.N) :=
    (List.perm_ext_iff_of_nodup hleafSeq_nd (List.nodup_finRange D.N)).mpr (fun x => by simp [hleafSeq_mem x])
  have hleafSeq_len : leafSeq.length = D.N := by rw [hleafSeq_perm.length_eq, List.length_finRange]
  -- Step 3 spec: `leafPos x = leafSeq.idxOf x`, `posLeaf p = leafSeq[p]`!
  let stepPos := fun (st : ℕ × (Fin D.N → Fin D.N) × (Fin D.N → Fin D.N)) (u : Fin NH.K) =>
    match leafOfNode u with
    | none => Comp.emit .arrayRead st
    | some x =>
      if hlt : st.1 < D.N then
        let p : Fin D.N := ⟨st.1, hlt⟩
        Comp.emitN .arrayWrite 3 (st.1 + 1, Function.update st.2.1 x p, Function.update st.2.2 p x)
      else Comp.emit .arrayRead st
  have hpos_fold : ∀ (ls : List (Fin NH.K)) (cnt : ℕ) (lp pl : Fin D.N → Fin D.N),
      (ls.filterMap leafOfNode).Nodup → (hlen : cnt + (ls.filterMap leafOfNode).length ≤ D.N) →
      let res := (Comp.foldlM stepPos (cnt, lp, pl) ls).val
      res.1 = cnt + (ls.filterMap leafOfNode).length ∧
      (∀ (j : ℕ) (hj : j < (ls.filterMap leafOfNode).length),
        res.2.1 ((ls.filterMap leafOfNode)[j]'hj) = ⟨cnt + j, by omega⟩ ∧
        res.2.2 ⟨cnt + j, by omega⟩ = (ls.filterMap leafOfNode)[j]'hj) ∧
      (∀ x ∉ ls.filterMap leafOfNode, res.2.1 x = lp x) ∧
      (∀ p : Fin D.N, p.val < cnt → res.2.2 p = pl p) := by
    intro ls
    induction ls with
    | nil =>
      intro cnt lp pl _ _
      rw [Fold.nil_val]
      exact ⟨by simp [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost], (fun j hj => by cases hj), fun _ _ => rfl, fun _ _ => rfl⟩
    | cons u rest ih =>
      intro cnt lp pl hnd hlen
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      cases hlu : leafOfNode u with
      | none =>
        have hxs : (u :: rest).filterMap leafOfNode = rest.filterMap leafOfNode := by simp [hlu]
        simp only [stepPos, hlu, Comp.emit_val]
        simp only [hxs] at hnd hlen ⊢
        exact ih cnt lp pl hnd hlen
      | some x =>
        have hxs : (u :: rest).filterMap leafOfNode = x :: rest.filterMap leafOfNode := by simp [hlu]
        have hnd' : (x :: rest.filterMap leafOfNode).Nodup := by rwa [← hxs]
        have hlen' : cnt + (rest.filterMap leafOfNode).length + 1 ≤ D.N := by
          have := hlen; rw [hxs, List.length_cons] at this; omega
        obtain ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd'
        have hcnt_lt : cnt < D.N := by omega
        let p0 : Fin D.N := ⟨cnt, hcnt_lt⟩
        have hstep_v : (stepPos (cnt, lp, pl) u).val =
            (cnt + 1, Function.update lp x p0, Function.update pl p0 x) := by
          simp [stepPos, hlu, hcnt_lt, p0]
        rw [hstep_v]
        have hrec := ih (cnt + 1) (Function.update lp x p0) (Function.update pl p0 x) hrest_nd (by omega)
        simp only [hxs, List.length_cons]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, add_zero]
            have hp0_eq : (⟨cnt, by omega⟩ : Fin D.N) = p0 := rfl
            rw [hp0_eq]
            refine ⟨by rw [hrec.2.2.1 x hx_not, Function.update_self],
              by rw [hrec.2.2.2 p0 (by dsimp only [p0]; omega), Function.update_self]⟩
          | succ j' =>
            simp only [List.getElem_cons_succ]
            have h := hrec.2.1 j' (by omega)
            have heq_f : (⟨cnt + 1 + j', by omega⟩ : Fin D.N) = ⟨cnt + (j' + 1), by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq_f] at h; exact h
        · intro y hy
          have hyx : y ≠ x := fun h => hy (h ▸ List.mem_cons_self ..)
          have hyr : y ∉ rest.filterMap leafOfNode := fun h => hy (List.mem_cons_of_mem _ h)
          rw [hrec.2.2.1 y hyr, Function.update_of_ne hyx]
        · intro p hp
          have hpne : p ≠ p0 := fun h => by subst h; dsimp only [p0] at hp; omega
          rw [hrec.2.2.2 p (by omega), Function.update_of_ne hpne]
  have hpos_all := hpos_fold hOrder 0 (fun _ => ⟨0, hN⟩) (fun _ => ⟨0, hN⟩) hleafSeq_nd (by rw [zero_add, hleafSeq_len])
  set leafPos := (Comp.foldlM stepPos (0, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩) hOrder).val.2.1
  set posLeaf := (Comp.foldlM stepPos (0, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩) hOrder).val.2.2
  have hlp_get : ∀ (j : ℕ) (hj : j < D.N),
      leafPos (leafSeq[j]'(by rw [hleafSeq_len]; exact hj)) = ⟨j, hj⟩ ∧
      posLeaf ⟨j, hj⟩ = leafSeq[j]'(by rw [hleafSeq_len]; exact hj) := fun j hj => by
    have h := hpos_all.2.1 j (by rw [hleafSeq_len]; exact hj)
    simpa using h
  have hlp_idx : ∀ x : Fin D.N, (leafPos x).val = leafSeq.idxOf x := by
    intro x
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hleafSeq_mem x)
    have h1 := (hlp_get j (by omega)).1
    rw [hjeq] at h1
    rw [h1]
    have hidx : leafSeq.idxOf x = j := by
      have hi_lt : leafSeq.idxOf x < leafSeq.length := List.idxOf_lt_length_iff.mpr (hleafSeq_mem x)
      exact (List.Nodup.getElem_inj_iff hleafSeq_nd).mp (by rw [List.getElem_idxOf hi_lt, hjeq])
    exact hidx.symm
  have hlp_pl : ∀ p : Fin D.N, leafPos (posLeaf p) = p := fun p => by
    have ⟨h1, h2⟩ := hlp_get p.val p.isLt
    rw [h2]; exact h1
  have hpl_lp : ∀ x : Fin D.N, posLeaf (leafPos x) = x := fun x => by
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hleafSeq_mem x)
    have ⟨h1, h2⟩ := hlp_get j (by omega)
    rw [← hjeq, h1, h2]
  -- Exact interval specification for every `u : Fin NH.K`:
  -- `hOrder = pre ++ forestSubtreeOrder childOrder NH.K u ++ suff`!
  -- So `leafSeq = pre.filterMap leafOfNode ++ (forestSubtreeOrder ... u).filterMap leafOfNode ++ suff.filterMap leafOfNode`!
  have hsub_leaf_nonempty : ∀ u : Fin NH.K, ((forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode).length ≥ 1 := by
    intro u
    -- Every `u` has at least one leaf below it!
    have hex_leaf : ∃ x : Fin D.N, NH.forest.IsAncestor u (NH.leaf x) := by
      have hgen : ∀ (rem : ℕ) (v : Fin NH.K), NH.K - NH.forest.depth v ≤ rem →
          ∃ x : Fin D.N, NH.forest.IsAncestor v (NH.leaf x) := by
        intro rem; induction rem with
        | zero => intro v hr; have := NH.forest.depth_lt v; omega
        | succ rem ih =>
          intro v hr
          by_cases hI : NH.isInternal v = true
          · have hdeg := NH.internal_deg_ge_two v hI
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c => NH.forest.parent c = some v).card)
            have hpc := (Finset.mem_filter.mp hc).2
            have hdc := NH.forest.depth_parent c v hpc
            have := NH.forest.depth_lt c
            obtain ⟨x, hx⟩ := ih c (by omega)
            exact ⟨x, NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hpc) hx⟩
          · have hnot : ¬ (v ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff v).mpr h)
            push Not at hnot; obtain ⟨x, rfl⟩ := hnot
            exact ⟨x, NH.forest.isAncestor_refl _⟩
      exact hgen NH.K u (by omega)
    obtain ⟨x, hx⟩ := hex_leaf
    have hxm : x ∈ (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode :=
      List.mem_filterMap.mpr ⟨NH.leaf x,
        (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K u (NH.leaf x) (by omega)).mpr hx,
        hlon_spec.1 x⟩
    exact List.length_pos_of_mem hxm
  -- Define mathematical `loSpec u` and `hiSpec u` from the slice of `leafSeq`!
  have hslice_leaves : ∀ u : Fin NH.K,
      ∃ (lo hi : ℕ), lo < hi ∧ hi ≤ D.N ∧
        (∀ x : Fin D.N, NH.forest.IsAncestor u (NH.leaf x) ↔ lo ≤ (leafPos x).val ∧ (leafPos x).val < hi) ∧
        (∀ x : Fin D.N, u = NH.leaf x → lo = (leafPos x).val ∧ hi = (leafPos x).val + 1) := by
    intro u
    obtain ⟨pre, suff, hord_eq⟩ := hfs.2.2.1 u
    have hls_eq : leafSeq = pre.filterMap leafOfNode ++
        (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode ++ suff.filterMap leafOfNode := by
      dsimp only [leafSeq]; rw [hhOrder_eq, hord_eq, List.filterMap_append, List.filterMap_append]
    set sPre := pre.filterMap leafOfNode
    set sSub := (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode
    set sSuff := suff.filterMap leafOfNode
    have hlen_sub : 1 ≤ sSub.length := hsub_leaf_nonempty u
    have hlen_tot : sPre.length + sSub.length + sSuff.length = D.N := by
      have := congrArg List.length hls_eq
      rw [hleafSeq_len, List.length_append, List.length_append] at this; omega
    refine ⟨sPre.length, sPre.length + sSub.length, by omega, by omega, ?_, ?_⟩
    · intro x
      rw [hlp_idx x]
      have hx_in_sub : x ∈ sSub ↔ NH.forest.IsAncestor u (NH.leaf x) := by
        simp only [sSub, List.mem_filterMap]
        constructor
        · rintro ⟨v, hv, hlv⟩
          have hveq : v = NH.leaf x := by
            by_cases hI : NH.isInternal v = true
            · rw [hlon_spec.2 v hI] at hlv; cases hlv
            · have hnot : ¬ (v ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff v).mpr h)
              push Not at hnot; obtain ⟨y, rfl⟩ := hnot
              rw [hlon_spec.1 y] at hlv; cases Option.some.inj hlv; rfl
          rw [hveq] at hv
          exact (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K u (NH.leaf x) (by omega)).mp hv
        · intro ha
          exact ⟨NH.leaf x,
            (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K u (NH.leaf x) (by omega)).mpr ha,
            hlon_spec.1 x⟩
      constructor
      · intro ha; exact idxOf_eq_of_slice hls_eq hleafSeq_nd x (hx_in_sub.mpr ha)
      · rintro ⟨h1, h2⟩; exact hx_in_sub.mp (mem_of_idxOf_in_slice hls_eq (hleafSeq_mem x) h1 h2)
    · intro x hux
      subst hux
      -- `forestSubtreeOrder` at a leaf is `[NH.leaf x]`, so `sSub = [x]`!
      have hsub_single : sSub = [x] := by
        have hmem_iff : ∀ y, y ∈ sSub ↔ y = x := by
          intro y
          have hy_s : y ∈ sSub ↔ NH.forest.IsAncestor (NH.leaf x) (NH.leaf y) := by
            simp only [sSub, List.mem_filterMap]
            constructor
            · rintro ⟨v, hv, hlv⟩
              have hveq : v = NH.leaf y := by
                by_cases hI : NH.isInternal v = true
                · rw [hlon_spec.2 v hI] at hlv; cases hlv
                · have hnot : ¬ (v ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff v).mpr h)
                  push Not at hnot; obtain ⟨z, rfl⟩ := hnot
                  rw [hlon_spec.1 z] at hlv; cases Option.some.inj hlv; rfl
              rw [hveq] at hv
              exact (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K (NH.leaf x) (NH.leaf y) (by omega)).mp hv
            · intro ha
              exact ⟨NH.leaf y,
                (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K (NH.leaf x) (NH.leaf y) (by omega)).mpr ha,
                hlon_spec.1 y⟩
          rw [hy_s]
          constructor
          · intro ha
            by_contra hne
            have hne_l : NH.leaf y ≠ NH.leaf x := fun h => hne (NH.leaf_inj h)
            have hlt : NH.forest.depth (NH.leaf x) < NH.forest.depth (NH.leaf y) := by
              rcases lt_or_eq_of_le ha.1 with h | h
              · exact h
              · exfalso; apply hne_l; have := ha.2; rw [h, NH.forest.ancestorAt_depth] at this; exact this
            set w := NH.forest.ancestorAt (NH.leaf y) (NH.forest.depth (NH.leaf x) + 1)
            have hdw : NH.forest.depth w = NH.forest.depth (NH.leaf x) + 1 := NH.forest.depth_ancestorAt (by omega)
            have haw : NH.forest.IsAncestor w (NH.leaf y) := NH.forest.isAncestor_ancestorAt (by omega)
            cases hpw : NH.forest.parent w with
            | none => have := NH.forest.depth_root w hpw; omega
            | some p =>
              have hdp := NH.forest.depth_parent w p hpw
              have hpeq := NH.forest.isAncestor_of_eq_depth
                (NH.forest.isAncestor_trans (NH.forest.isAncestor_parent hpw) haw) ha (by omega)
              exact NH.leaf_is_leaf x w (hpeq ▸ hpw)
          · rintro rfl; exact NH.forest.isAncestor_refl _
        have hnd_sub : sSub.Nodup := by
          have h := hleafSeq_nd; rw [hls_eq] at h
          exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
        cases hs : sSub with
        | nil => have := (hmem_iff x).mpr rfl; rw [hs] at this; cases this
        | cons a tl =>
          have ha : a = x := (hmem_iff a).mp (by rw [hs]; exact List.mem_cons_self ..)
          subst ha
          cases tl with
          | nil => rfl
          | cons b tl2 =>
            exfalso
            have hb : b = a := (hmem_iff b).mp (by rw [hs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            subst hb; rw [hs, List.nodup_cons] at hnd_sub
            exact hnd_sub.1 (List.mem_cons_self ..)
      have hidx_eq : leafSeq.idxOf x = sPre.length := by
        have h := idxOf_eq_of_slice hls_eq hleafSeq_nd x (by rw [hsub_single]; exact List.mem_cons_self ..)
        rw [hsub_single, List.length_singleton] at h; omega
      rw [hlp_idx x, hidx_eq, hsub_single, List.length_singleton]
      exact ⟨rfl, rfl⟩
  -- Uniqueness of `[lo, hi)` determined by `hslice_leaves`!
  have hlo_hi_unique : ∀ u lo1 hi1 lo2 hi2,
      lo1 < hi1 → lo2 < hi2 →
      (∀ x : Fin D.N, NH.forest.IsAncestor u (NH.leaf x) ↔ lo1 ≤ (leafPos x).val ∧ (leafPos x).val < hi1) →
      (∀ x : Fin D.N, NH.forest.IsAncestor u (NH.leaf x) ↔ lo2 ≤ (leafPos x).val ∧ (leafPos x).val < hi2) →
      hi1 ≤ D.N → hi2 ≤ D.N → lo1 = lo2 ∧ hi1 = hi2 := by
    intro u lo1 hi1 lo2 hi2 hlt1 hlt2 h1 h2 hle1 hle2
    have hmem_p : ∀ p : ℕ, p < D.N → (lo1 ≤ p ∧ p < hi1 ↔ lo2 ≤ p ∧ p < hi2) := by
      intro p hp
      have h := (h1 (posLeaf ⟨p, hp⟩)).symm.trans (h2 (posLeaf ⟨p, hp⟩))
      rwa [hlp_pl] at h
    have h1a := (hmem_p lo1 (by omega)).mp ⟨le_refl _, hlt1⟩
    have h2a := (hmem_p lo2 (by omega)).mpr ⟨le_refl _, hlt2⟩
    have h1b := (hmem_p (hi1 - 1) (by omega)).mp ⟨by omega, by omega⟩
    have h2b := (hmem_p (hi2 - 1) (by omega)).mpr ⟨by omega, by omega⟩
    exact ⟨by omega, by omega⟩
  -- Step 4 spec: the bottom-up fold over `hOrder.reverse` computes the exact unique `(lo, hi)` for every `u`!
  let stepInt := fun (st : (Fin NH.K → ℕ) × (Fin NH.K → ℕ)) (u : Fin NH.K) =>
    match leafOfNode u with
    | some x =>
      let p := (leafPos x).val
      Comp.emitN .arrayWrite 2 (Function.update st.1 u p, Function.update st.2 u (p + 1))
    | none =>
      match childOrder u with
      | [] => Comp.emit .arrayRead st
      | c0 :: cs =>
        let cLast := (c0 :: cs).getLast (List.cons_ne_nil c0 cs)
        Comp.emitN .arrayWrite 2 (Function.update st.1 u (st.1 c0), Function.update st.2 u (st.2 cLast))
  -- Also prove the exact children concatenation property on `forestSubtreeOrder`!
  have hchildren_concat : ∀ (X : Fin NH.K) (hXI : NH.isInternal X = true),
      ∀ (lo hi : Fin NH.K → ℕ),
      (∀ u, lo u < hi u ∧ hi u ≤ D.N ∧
        ∀ x : Fin D.N, NH.forest.IsAncestor u (NH.leaf x) ↔ lo u ≤ (leafPos x).val ∧ (leafPos x).val < hi u) →
      ∀ (hpos : 0 < (childOrder X).length),
        lo X = lo ((childOrder X)[0]'hpos) ∧
        hi X = hi ((childOrder X)[(childOrder X).length - 1]'(by omega)) ∧
        ∀ (t : ℕ) (ht : t + 1 < (childOrder X).length),
          hi ((childOrder X)[t]'(by omega)) = lo ((childOrder X)[t + 1]'ht) := by
    intro X hXI lo hi hspec hpos
    obtain ⟨pre, suff, hord_eq⟩ := hfs.2.2.1 X
    have hKpos : 0 < NH.K := by have := X.isLt; omega
    have hsubX : forestSubtreeOrder childOrder NH.K X =
        X :: (childOrder X).flatMap (forestSubtreeOrder childOrder (NH.K - 1)) := by
      have hgen : ∀ n : ℕ, 0 < n → forestSubtreeOrder childOrder n X =
          X :: (childOrder X).flatMap (forestSubtreeOrder childOrder (n - 1)) := by
        intro n hn; cases n with | zero => omega | succ n' => rfl
      exact hgen NH.K hKpos
    have hsub_eq_K : ∀ c ∈ childOrder X,
        forestSubtreeOrder childOrder (NH.K - 1) c = forestSubtreeOrder childOrder NH.K c := by
      intro c hc
      have hpc := (hco_mem X c).mp hc
      have hdc := NH.forest.depth_parent c X hpc
      exact forestSubtreeOrder_eq_of_ge NH.forest childOrder hco_mem (NH.K - 1) NH.K c (by omega) (by omega)
    have hsubX_K : forestSubtreeOrder childOrder NH.K X =
        X :: (childOrder X).flatMap (forestSubtreeOrder childOrder NH.K) := by
      rw [hsubX]; congr 1; exact List.flatMap_congr hsub_eq_K
    have hls_X : leafSeq = pre.filterMap leafOfNode ++
        ((childOrder X).flatMap (fun c => (forestSubtreeOrder childOrder NH.K c).filterMap leafOfNode)) ++
        suff.filterMap leafOfNode := by
      dsimp only [leafSeq]
      rw [hhOrder_eq, hord_eq, hsubX_K, List.filterMap_append, List.filterMap_append,
        List.filterMap_cons, hlon_spec.2 X hXI, List.filterMap_flatMap]
    -- Helper: for any prefix `t ≤ (childOrder X).length`, the `t`-th child occupies `[preLen + sum_{j<t} len_j, preLen + sum_{j≤t} len_j)`!
    let chSub : ℕ → List (Fin D.N) := fun t =>
      if ht : t < (childOrder X).length then
        (forestSubtreeOrder childOrder NH.K ((childOrder X)[t]'ht)).filterMap leafOfNode
      else []
    have hch_bounds : ∀ (t : ℕ) (ht : t < (childOrder X).length),
        let c := (childOrder X)[t]'ht
        let prefLen := (pre.filterMap leafOfNode).length +
          (((childOrder X).take t).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode)).length
        lo c = prefLen ∧ hi c = prefLen + (chSub t).length := by
      intro t ht c prefLen
      have hsplit_ch : childOrder X = (childOrder X).take t ++ c :: (childOrder X).drop (t + 1) := by
        rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
      have hls_c : leafSeq = (pre.filterMap leafOfNode ++
            ((childOrder X).take t).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode)) ++
          (forestSubtreeOrder childOrder NH.K c).filterMap leafOfNode ++
          (((childOrder X).drop (t + 1)).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode) ++
            suff.filterMap leafOfNode) := by
        conv_lhs => rw [hls_X, hsplit_ch]
        simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      have hlen_c : 1 ≤ ((forestSubtreeOrder childOrder NH.K c).filterMap leafOfNode).length :=
        hsub_leaf_nonempty c
      have hlen_le : prefLen + ((forestSubtreeOrder childOrder NH.K c).filterMap leafOfNode).length ≤ D.N := by
        have := congrArg List.length hls_c
        rw [hleafSeq_len, List.length_append, List.length_append, List.length_append] at this
        dsimp only [prefLen]; omega
      have hmem_c : ∀ x : Fin D.N, NH.forest.IsAncestor c (NH.leaf x) ↔
          prefLen ≤ (leafPos x).val ∧ (leafPos x).val < prefLen + ((forestSubtreeOrder childOrder NH.K c).filterMap leafOfNode).length := by
        intro x
        rw [hlp_idx x]
        have hx_sub : x ∈ (forestSubtreeOrder childOrder NH.K c).filterMap leafOfNode ↔ NH.forest.IsAncestor c (NH.leaf x) := by
          simp only [List.mem_filterMap]
          constructor
          · rintro ⟨v, hv, hlv⟩
            have hveq : v = NH.leaf x := by
              by_cases hI : NH.isInternal v = true
              · rw [hlon_spec.2 v hI] at hlv; cases hlv
              · have hnot : ¬ (v ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff v).mpr h)
                push Not at hnot; obtain ⟨y, rfl⟩ := hnot
                rw [hlon_spec.1 y] at hlv; cases Option.some.inj hlv; rfl
            rw [hveq] at hv
            exact (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K c (NH.leaf x) (by omega)).mp hv
          · intro ha
            exact ⟨NH.leaf x,
              (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K c (NH.leaf x) (by omega)).mpr ha,
              hlon_spec.1 x⟩
        have hplen : (pre.filterMap leafOfNode ++
            ((childOrder X).take t).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode)).length = prefLen := by
          simp [prefLen]
        constructor
        · intro ha
          have h := idxOf_eq_of_slice hls_c hleafSeq_nd x (hx_sub.mpr ha)
          rwa [hplen] at h
        · rintro ⟨h1, h2⟩
          rw [← hplen] at h1 h2
          exact hx_sub.mp (mem_of_idxOf_in_slice hls_c (hleafSeq_mem x) h1 h2)
      have huniq := hlo_hi_unique c (lo c) (hi c) prefLen
        (prefLen + ((forestSubtreeOrder childOrder NH.K c).filterMap leafOfNode).length)
        (hspec c).1 (by omega) (hspec c).2.2 hmem_c (hspec c).2.1 hlen_le
      simpa [chSub, ht] using huniq
    -- Also get `lo X` and `hi X` directly from `hls_X`:
    have hX_bounds : lo X = (pre.filterMap leafOfNode).length ∧
        hi X = (pre.filterMap leafOfNode).length +
          ((childOrder X).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode)).length := by
      have hlen_X : 1 ≤ ((childOrder X).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode)).length := by
        have h := hsub_leaf_nonempty X
        rwa [hsubX_K, List.filterMap_cons, hlon_spec.2 X hXI, List.filterMap_flatMap] at h
      have hlen_le : (pre.filterMap leafOfNode).length +
          ((childOrder X).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode)).length ≤ D.N := by
        have := congrArg List.length hls_X
        rw [hleafSeq_len, List.length_append, List.length_append] at this; omega
      have hmem_X : ∀ x : Fin D.N, NH.forest.IsAncestor X (NH.leaf x) ↔
          (pre.filterMap leafOfNode).length ≤ (leafPos x).val ∧
          (leafPos x).val < (pre.filterMap leafOfNode).length +
            ((childOrder X).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode)).length := by
        intro x
        rw [hlp_idx x]
        have hx_sub : x ∈ (childOrder X).flatMap (fun u => (forestSubtreeOrder childOrder NH.K u).filterMap leafOfNode) ↔
            NH.forest.IsAncestor X (NH.leaf x) := by
          rw [← List.filterMap_flatMap]
          have heq : (forestSubtreeOrder childOrder NH.K X).filterMap leafOfNode =
              ((childOrder X).flatMap (forestSubtreeOrder childOrder NH.K)).filterMap leafOfNode := by
            rw [hsubX_K, List.filterMap_cons, hlon_spec.2 X hXI]
          rw [← heq, List.mem_filterMap]
          constructor
          · rintro ⟨v, hv, hlv⟩
            have hveq : v = NH.leaf x := by
              by_cases hI : NH.isInternal v = true
              · rw [hlon_spec.2 v hI] at hlv; cases hlv
              · have hnot : ¬ (v ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff v).mpr h)
                push Not at hnot; obtain ⟨y, rfl⟩ := hnot
                rw [hlon_spec.1 y] at hlv; cases Option.some.inj hlv; rfl
            rw [hveq] at hv
            exact (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K X (NH.leaf x) (by omega)).mp hv
          · intro ha
            exact ⟨NH.leaf x,
              (forestSubtreeOrder_mem NH.forest childOrder hco_mem NH.K X (NH.leaf x) (by omega)).mpr ha,
              hlon_spec.1 x⟩
        constructor
        · intro ha; exact idxOf_eq_of_slice hls_X hleafSeq_nd x (hx_sub.mpr ha)
        · rintro ⟨h1, h2⟩; exact hx_sub.mp (mem_of_idxOf_in_slice hls_X (hleafSeq_mem x) h1 h2)
      exact hlo_hi_unique X (lo X) (hi X) _ _ (hspec X).1 (by omega) (hspec X).2.2 hmem_X (hspec X).2.1 hlen_le
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hch_bounds 0 hpos
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, add_zero] at h0
      rw [hX_bounds.1, h0.1]
    · have hlast := hch_bounds ((childOrder X).length - 1) (by omega)
      rw [hX_bounds.2, hlast.2]
      have htake_last : (childOrder X).take ((childOrder X).length - 1) ++
          [(childOrder X)[(childOrder X).length - 1]'(by omega)] = childOrder X := by
        have h1 : (childOrder X).take ((childOrder X).length - 1) ++
            (childOrder X)[(childOrder X).length - 1]'(by omega) :: (childOrder X).drop ((childOrder X).length - 1 + 1) =
            childOrder X := by
          rw [← List.drop_eq_getElem_cons (by omega : (childOrder X).length - 1 < (childOrder X).length),
            List.take_append_drop]
        have hdrop : (childOrder X).drop ((childOrder X).length - 1 + 1) = [] :=
          List.drop_eq_nil_iff.mpr (by omega)
        rwa [hdrop] at h1
      conv_lhs => rw [← htake_last]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, chSub, Nat.sub_lt hpos Nat.zero_lt_one, ↓reduceDIte]
      omega
    · intro t ht
      have h1 := hch_bounds t (by omega)
      have h2 := hch_bounds (t + 1) ht
      rw [h1.2, h2.1]
      have htake_succ : (childOrder X).take (t + 1) =
          (childOrder X).take t ++ [(childOrder X)[t]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htake_succ]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, chSub, show t < (childOrder X).length by omega, ↓reduceDIte]
      omega
  -- Now prove Step 4 computes the exact unique `(lo, hi)` for every `u`!
  let loSpec : Fin NH.K → ℕ := fun u => Classical.choose (hslice_leaves u)
  let hiSpec : Fin NH.K → ℕ := fun u => Classical.choose (Classical.choose_spec (hslice_leaves u))
  have hspec_all : ∀ u, loSpec u < hiSpec u ∧ hiSpec u ≤ D.N ∧
      (∀ x : Fin D.N, NH.forest.IsAncestor u (NH.leaf x) ↔ loSpec u ≤ (leafPos x).val ∧ (leafPos x).val < hiSpec u) ∧
      (∀ x : Fin D.N, u = NH.leaf x → loSpec u = (leafPos x).val ∧ hiSpec u = (leafPos x).val + 1) :=
    fun u => Classical.choose_spec (Classical.choose_spec (hslice_leaves u))
  have hrev_nd : hOrder.reverse.Nodup := List.nodup_reverse.mpr hhOrder_nd
  have hrev_par : ∀ u p, NH.forest.parent u = some p → hOrder.reverse.idxOf u < hOrder.reverse.idxOf p := by
    intro u p hp
    have hlt := hfs.2.2.2 u p hp
    rw [← hhOrder_eq] at hlt
    have hu_m : u ∈ hOrder := hhOrder_perm.mem_iff.mpr (List.mem_finRange u)
    have hp_m : p ∈ hOrder := hhOrder_perm.mem_iff.mpr (List.mem_finRange p)
    have hlen : hOrder.reverse.length = hOrder.length := List.length_reverse
    have hiu : hOrder.idxOf u < hOrder.length := List.idxOf_lt_length_iff.mpr hu_m
    have hip : hOrder.idxOf p < hOrder.length := List.idxOf_lt_length_iff.mpr hp_m
    have hru : hOrder.reverse.idxOf u = hOrder.length - 1 - hOrder.idxOf u := by
      have hget : hOrder.reverse[hOrder.length - 1 - hOrder.idxOf u]'(by rw [hlen]; omega) = u := by
        rw [List.getElem_reverse]
        have hidx : hOrder.length - 1 - (hOrder.length - 1 - hOrder.idxOf u) = hOrder.idxOf u := by omega
        simp only [hidx, List.getElem_idxOf hiu]
      have hi1 := List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hu_m)
      exact (List.Nodup.getElem_inj_iff hrev_nd).mp (by rw [List.getElem_idxOf hi1, hget])
    have hrp : hOrder.reverse.idxOf p = hOrder.length - 1 - hOrder.idxOf p := by
      have hget : hOrder.reverse[hOrder.length - 1 - hOrder.idxOf p]'(by rw [hlen]; omega) = p := by
        rw [List.getElem_reverse]
        have hidx : hOrder.length - 1 - (hOrder.length - 1 - hOrder.idxOf p) = hOrder.idxOf p := by omega
        simp only [hidx, List.getElem_idxOf hip]
      have hi1 := List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hp_m)
      exact (List.Nodup.getElem_inj_iff hrev_nd).mp (by rw [List.getElem_idxOf hi1, hget])
    omega
  have hint_fold : ∀ (ls : List (Fin NH.K)) (st : (Fin NH.K → ℕ) × (Fin NH.K → ℕ)),
      ls.Nodup →
      (∀ u p, u ∈ ls → p ∈ ls → NH.forest.parent u = some p → ls.idxOf u < ls.idxOf p) →
      (∀ u, u ∉ ls → st.1 u = loSpec u ∧ st.2 u = hiSpec u) →
      ∀ u, (Comp.foldlM stepInt st ls).val.1 u = loSpec u ∧ (Comp.foldlM stepInt st ls).val.2 u = hiSpec u := by
    intro ls
    induction ls with
    | nil => intro st _ _ h u; rw [Fold.nil_val]; exact h u (by simp)
    | cons u rest ih =>
      intro st hnd hord hnot v
      obtain ⟨hu_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [Comp.foldlM, Comp.emit_bindProduced_val, Comp.emit_bindProduced_cost, Comp.emit_val, Comp.emit_cost, Comp.bind_val']
      apply ih (stepInt st u).val hrest_nd
      · intro a p ha hp hpar'
        have hlt := hord a p (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hp) hpar'
        have hau : a ≠ u := fun h => hu_not (h ▸ ha)
        have hpu : p ≠ u := fun h => hu_not (h ▸ hp)
        rw [List.idxOf_cons_ne _ hau.symm, List.idxOf_cons_ne _ hpu.symm] at hlt; omega
      · intro w hw
        by_cases hwu : w = u
        · subst hwu
          cases hlu : leafOfNode w with
          | some x =>
            have hwx : w = NH.leaf x := by
              by_cases hI : NH.isInternal w = true
              · rw [hlon_spec.2 w hI] at hlu; cases hlu
              · have hnot' : ¬ (w ∉ Set.range NH.leaf) := fun h => hI ((NH.isInternal_iff w).mpr h)
                push Not at hnot'; obtain ⟨y, rfl⟩ := hnot'
                rw [hlon_spec.1 y] at hlu; cases Option.some.inj hlu; rfl
            simp only [stepInt, hlu, Comp.emitN_val, Function.update_self]
            have := (hspec_all w).2.2.2 x hwx
            exact ⟨this.1.symm, this.2.symm⟩
          | none =>
            have hwI : NH.isInternal w = true := by
              by_contra hF
              have hnot' : ¬ (w ∉ Set.range NH.leaf) := fun h => hF ((NH.isInternal_iff w).mpr h)
              push Not at hnot'; obtain ⟨x, rfl⟩ := hnot'
              rw [hlon_spec.1 x] at hlu; cases hlu
            have hdeg := NH.internal_deg_ge_two w hwI
            have hpos : 0 < (childOrder w).length := by
              rw [← List.toFinset_card_of_nodup (hco_nd w)]
              have heq : (childOrder w).toFinset = Finset.univ.filter (fun c => NH.forest.parent c = some w) := by
                ext c; simp [hco_mem]
              rw [heq]; omega
            cases hco : childOrder w with
            | nil => rw [hco] at hpos; cases hpos
            | cons c0 cs =>
              simp only [stepInt, hlu, hco, Comp.emitN_val, Function.update_self]
              set cLast := (c0 :: cs).getLast (List.cons_ne_nil c0 cs)
              have hc0_p : NH.forest.parent c0 = some w := (hco_mem w c0).mp (by rw [hco]; exact List.mem_cons_self ..)
              have hcL_p : NH.forest.parent cLast = some w :=
                (hco_mem w cLast).mp (by rw [hco]; exact List.getLast_mem _)
              have hc0_not : c0 ∉ w :: rest := fun hm => by
                have := hord c0 w hm (List.mem_cons_self ..) hc0_p
                rw [List.idxOf_cons_self] at this; omega
              have hcL_not : cLast ∉ w :: rest := fun hm => by
                have := hord cLast w hm (List.mem_cons_self ..) hcL_p
                rw [List.idxOf_cons_self] at this; omega
              rw [(hnot c0 hc0_not).1, (hnot cLast hcL_not).2]
              have hcc := hchildren_concat w hwI loSpec hiSpec
                (fun z => ⟨(hspec_all z).1, (hspec_all z).2.1, (hspec_all z).2.2.1⟩) hpos
              have h0_eq : (childOrder w)[0]'hpos = c0 := by simp [hco]
              have hL_eq : (childOrder w)[(childOrder w).length - 1]'(by omega) = cLast := by
                have hne : childOrder w ≠ [] := by rw [hco]; simp
                rw [← List.getLast_eq_getElem hne]; simp [hco, cLast]
              rw [h0_eq, hL_eq] at hcc
              exact ⟨hcc.1.symm, hcc.2.1.symm⟩
        · have hwn : w ∉ u :: rest := fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hwu rfl; exact hw hr
          cases hlu : leafOfNode u with
          | some x => simp [stepInt, hlu, Function.update_of_ne hwu, hnot w hwn]
          | none =>
            cases hco : childOrder u with
            | nil => simp [stepInt, hlu, hco, hnot w hwn]
            | cons c0 cs => simp [stepInt, hlu, hco, Function.update_of_ne hwu, hnot w hwn]
  have hint_all := hint_fold hOrder.reverse (fun _ => 0, fun _ => 0) hrev_nd
    (fun u p _ _ hp => hrev_par u p hp)
    (fun u hu => absurd (List.mem_reverse.mpr (hhOrder_perm.mem_iff.mpr (List.mem_finRange u))) hu)
  set leafLo := (Comp.foldlM stepInt (fun _ => 0, fun _ => 0) hOrder.reverse).val.1
  set leafHi := (Comp.foldlM stepInt (fun _ => 0, fun _ => 0) hOrder.reverse).val.2
  have hlo_eq : leafLo = loSpec := funext fun u => (hint_all u).1
  have hhi_eq : leafHi = hiSpec := funext fun u => (hint_all u).2
  -- Cost bound: `≤ 6 * D.N + 24 * NH.K + 4`
  have hcost : (buildLeafLayout NH hN childOrder).cost ≤ 6 * D.N + 24 * NH.K + 4 := by
    unfold buildLeafLayout
    simp only [Comp.bind_cost', Comp.pure_cost, add_zero]
    have c1 : (Comp.foldlM (fun (m : Fin NH.K → Option (Fin D.N)) (x : Fin D.N) =>
        Comp.emit .arrayWrite (Function.update m (NH.leaf x) (some x)))
        (fun _ => none) (List.finRange D.N)).cost ≤ 6 * D.N + 1 := by
      have h := Comp.foldlM_cost_le
        (fun (m : Fin NH.K → Option (Fin D.N)) (x : Fin D.N) =>
          Comp.emit .arrayWrite (Function.update m (NH.leaf x) (some x)))
        1 (fun _ _ => by simp) (fun _ => none) (List.finRange D.N)
      simpa [List.length_finRange] using h
    have c2 : (forestDfsOrder NH.rootOrder childOrder).cost ≤ 8 * NH.K + 1 := by
      have h := hdf.2
      rw [←hhOrder_eq,hhOrder_perm.length_eq,List.length_finRange] at h
      exact h
    have c3 : (Comp.foldlM stepPos (0, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩) hOrder).cost ≤ 8 * NH.K + 1 := by
      have h := Comp.foldlM_cost_le stepPos 3
        (fun st u => by
          dsimp only [stepPos]
          cases leafOfNode u with
          | none => simp
          | some x => by_cases hlt : st.1 < D.N <;> simp [hlt])
        (0, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩) hOrder
      rw [hhOrder_perm.length_eq, List.length_finRange] at h; exact h
    have c4 : (reverseComp hOrder).cost = NH.K := by
      simp [reverseComp, hhOrder_perm.length_eq, List.length_finRange]
    have c5 : (Comp.foldlM stepInt (fun _ => 0, fun _ => 0) (reverseComp hOrder).val).cost ≤ 7 * NH.K + 1 := by
      have h := Comp.foldlM_cost_le stepInt 2
        (fun st u => by
          dsimp only [stepInt]
          cases leafOfNode u with
          | some x => simp
          | none => cases childOrder u <;> simp)
        (fun _ => 0, fun _ => 0) (reverseComp hOrder).val
      have hlen : (reverseComp hOrder).val.length = NH.K := by
        simp [reverseComp, hhOrder_perm.length_eq, List.length_finRange]
      rw [hlen] at h; exact h
    change (Comp.foldlM (fun (m : Fin NH.K → Option (Fin D.N)) (x : Fin D.N) =>
        Comp.emit .arrayWrite (Function.update m (NH.leaf x) (some x)))
        (fun _ => none) (List.finRange D.N)).cost +
      ((forestDfsOrder NH.rootOrder childOrder).cost +
      ((Comp.foldlM stepPos (0, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩) hOrder).cost +
      ((reverseComp hOrder).cost +
      (Comp.foldlM stepInt (fun _ => 0, fun _ => 0) (reverseComp hOrder).val).cost))) ≤ _
    omega
  unfold buildLeafLayout
  simp only [Comp.bind_val', Comp.pure_val]
  refine ⟨hlp_pl, hpl_lp, ?_, ?_, ?_, ?_, hcost⟩
  · intro u; change leafLo u < leafHi u ∧ leafHi u ≤ D.N
    rw [hlo_eq, hhi_eq]; exact ⟨(hspec_all u).1, (hspec_all u).2.1⟩
  · intro u x; change NH.forest.IsAncestor u (NH.leaf x) ↔ leafLo u ≤ (leafPos x).val ∧ (leafPos x).val < leafHi u
    rw [hlo_eq, hhi_eq]; exact (hspec_all u).2.2.1 x
  · intro x; change leafLo (NH.leaf x) = (leafPos x).val ∧ leafHi (NH.leaf x) = (leafPos x).val + 1
    rw [hlo_eq, hhi_eq]; exact (hspec_all (NH.leaf x)).2.2.2 x rfl
  · intro X hXI hpos
    change leafLo X = leafLo ((childOrder X)[0]'hpos) ∧
      leafHi X = leafHi ((childOrder X)[(childOrder X).length - 1]'(by omega)) ∧
      ∀ t (ht : t + 1 < (childOrder X).length),
        leafHi ((childOrder X)[t]'(by omega)) = leafLo ((childOrder X)[t + 1]'ht)
    rw [hlo_eq, hhi_eq]
    exact hchildren_concat X hXI loSpec hiSpec
      (fun u => ⟨(hspec_all u).1, (hspec_all u).2.1, (hspec_all u).2.2.1⟩) hpos

/-! ## Section 6: Final Assembly (`orderChildren`) and Cost Bound (Lemma 4.5) -/

/-- **Lemma 4.4 (`lem:tour`) & Lemma 4.5 (`lem:gaps`)**:
Ordered normalized hierarchy extending `NormalizedHierarchy D` with:
- Topological child orders `childOrder X` for light interchild arcs (`< nu X`)
- Final representatives `rep c` (`rep (leaf x) = x`)
- Bidirectional physical gap certificates `gap X t` satisfying Lemma 4.4 and Lemma 4.5
- Hierarchy-leaf DFS layout (`leafPos`, `posLeaf`, `leafLo`, `leafHi`). -/
structure OrderedNormalizedHierarchy {phys : Multigraph} (D : StateGraph phys) extends
    NormalizedHierarchy D where
  childOrder : Fin K → List (Fin K)
  childOrder_nodup : ∀ X, (childOrder X).Nodup
  childOrder_mem : ∀ X c, c ∈ childOrder X ↔ forest.parent c = some X
  childOrder_topo : ∀ (X c1 c2 : Fin K) (e : Fin D.M),
    isInternal X = true →
    forest.parent c1 = some X → forest.parent c2 = some X → c1 ≠ c2 →
    forest.IsAncestor c1 (leaf (D.src e)) →
    forest.IsAncestor c2 (leaf (D.dst e)) →
    D.len e < nu X →
    (childOrder X).idxOf c1 < (childOrder X).idxOf c2
  rep : Fin K → Fin D.N
  rep_below : ∀ c, forest.IsAncestor c (leaf (rep c))
  rep_leaf : ∀ x, rep (leaf x) = x
  gap : Fin K → ℕ → ℝ
  gap_nonneg : ∀ X t, 0 ≤ gap X t
  gap_certified : ∀ (X : Fin K) (t : ℕ) (ht : t + 1 < (childOrder X).length),
    let c1 := (childOrder X)[t]'(by omega)
    let c2 := (childOrder X)[t + 1]'ht
    phys.dist (D.proj (rep c1)) (D.proj (rep c2)) ≤ (gap X t : WithTop ℝ) ∧
    phys.dist (D.proj (rep c2)) (D.proj (rep c1)) ≤ (gap X t : WithTop ℝ)
  /-- **Lemma 4.4 (`lem:tour`)**: Per-node tour length bound. -/
  tour_len_le : ∀ (X : Fin K), isInternal X = true →
    (∑ t ∈ Finset.range ((childOrder X).length - 1), gap X t) ≤
      2 * (∑ c ∈ Finset.univ.filter (fun c : Fin K => forest.parent c = some X), S c) +
      2 * ((childOrder X).length : ℝ) * nu X + 2 * S X
  /-- **Lemma 4.5 (`lem:gaps`)**: Global normalized gap sum bound `≤ 28 * c0 * N`. -/
  sum_gaps_div_nu_le :
    (∑ X ∈ Finset.univ.filter (fun X : Fin K => isInternal X = true),
      (∑ t ∈ Finset.range ((childOrder X).length - 1), gap X t) / nu X) ≤
    28 * c0 * (D.N : ℝ)
  /-- Hierarchy-leaf DFS layout respecting `rootOrder` and `childOrder`. -/
  leafPos : Fin D.N → Fin D.N
  posLeaf : Fin D.N → Fin D.N
  leafPos_posLeaf : ∀ p, leafPos (posLeaf p) = p
  posLeaf_leafPos : ∀ x, posLeaf (leafPos x) = x
  leafLo : Fin K → ℕ
  leafHi : Fin K → ℕ
  leafInterval_bounds : ∀ u, leafLo u < leafHi u ∧ leafHi u ≤ D.N
  leafInterval_mem : ∀ u (x : Fin D.N),
    forest.IsAncestor u (leaf x) ↔ leafLo u ≤ (leafPos x).val ∧ (leafPos x).val < leafHi u
  leafInterval_leaf : ∀ x,
    leafLo (leaf x) = (leafPos x).val ∧ leafHi (leaf x) = (leafPos x).val + 1
  leafInterval_children : ∀ (X : Fin K), isInternal X = true →
    ∀ (hpos : 0 < (childOrder X).length),
      leafLo X = leafLo ((childOrder X)[0]'hpos) ∧
      leafHi X = leafHi ((childOrder X)[(childOrder X).length - 1]'(by omega)) ∧
      ∀ (t : ℕ) (ht : t + 1 < (childOrder X).length),
        leafHi ((childOrder X)[t]'(by omega)) = leafLo ((childOrder X)[t + 1]'ht)

/-- Helper: convert `fPreNat : Fin D.N → ℕ` (with `fPreNat x < D.N`) into `Fin D.N → Fin D.N`. -/
private def mkFPre {N : ℕ} (hN : 0 < N) (fPreNat : Fin N → ℕ) : Fin N → Fin N :=
  fun x => if h : fPreNat x < N then ⟨fPreNat x, h⟩ else ⟨0, hN⟩

/-- Pure assembly of `OrderedNormalizedHierarchy D` from the traced sub-computations
(factored out of `orderChildren` so cost proofs unfold only the short `Comp` chain). -/
private noncomputable def assembleOrderedNormalized {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hN : 0 < D.N) : OrderedNormalizedHierarchy D :=
  let fIdx := (buildTreeQueries NH.F).val
  let hIdx := (buildTreeQueries NH.forest).val
  let fCh := (buildForestChildren NH.F).val
  let fRoots := (List.finRange D.N).filter (fun x => decide (NH.F.parent x = none))
  let fOrder := (forestDfsOrder fRoots fCh).val
  let fPreNat := (buildPosMap (fun _ => 0) 0 fOrder).val
  let fPre := mkFPre hN fPreNat
  let fRootDist := (computeFRootDist NH fOrder).val
  let hCh := (buildForestChildren NH.forest).val
  let hOrder := (forestDfsOrder NH.rootOrder hCh).val
  let revHOrder := (reverseComp hOrder).val
  let provRep := (computeProvRep NH hN hCh revHOrder).val
  let sortedCh := (buildSortedChildren NH fPre provRep).val
  let lightArcs := (classifyLightArcs NH hIdx).val
  let outLight := (buildSortedOutLight NH fPre lightArcs).val
  let starts := (computeCyclicStarts NH fPre provRep lightArcs outLight).val
  let outArrs := (buildOutArrays NH outLight).val
  let dfsRes := (runAllChildDFS NH fIdx fRootDist sortedCh provRep outArrs.1 outArrs.2 starts.1 starts.2).val
  let layout := (buildLeafLayout NH hN dfsRes.1).val
  by
    have hfCh_s := buildForestChildren_spec NH.F
    have hfRoots_nd : fRoots.Nodup := (List.nodup_finRange D.N).filter _
    have hfRoots_mem : ∀ r, r ∈ fRoots ↔ NH.F.parent r = none := fun r => by
      simp [fRoots, List.mem_finRange]
    have hfFull_s := forestFullOrder_spec NH.F fRoots fCh hfRoots_nd hfRoots_mem hfCh_s.1 hfCh_s.2.1
    have hfDfs_s := forestDfsOrder_spec fRoots fCh
    have hfOrder_eq : fOrder = forestFullOrder fRoots fCh := hfDfs_s.1
    have hfOrder_nd : fOrder.Nodup := hfOrder_eq ▸ hfFull_s.1
    have hfOrder_perm : fOrder.Perm (List.finRange D.N) := hfOrder_eq ▸ hfFull_s.2.1
    have hfOrder_par : ∀ x p, NH.F.parent x = some p → fOrder.idxOf p < fOrder.idxOf x :=
      hfOrder_eq ▸ hfFull_s.2.2.2
    have hpos_s := buildPosMap_spec (fun _ => 0) 0 fOrder hfOrder_nd
    have hfPre_val : ∀ x : Fin D.N, (fPre x).val = fOrder.idxOf x := by
      intro x
      have hx_m : x ∈ fOrder := hfOrder_perm.mem_iff.mpr (List.mem_finRange x)
      have hlt : fOrder.idxOf x < fOrder.length := List.idxOf_lt_length_iff.mpr hx_m
      have hlen : fOrder.length = D.N := by rw [hfOrder_perm.length_eq, List.length_finRange]
      have hnat : fPreNat x = fOrder.idxOf x := by
        have h := hpos_s.1 (fOrder.idxOf x) hlt
        rw [List.getElem_idxOf hlt, zero_add] at h; exact h
      dsimp only [fPre, mkFPre]
      rw [hnat]; simp [show fOrder.idxOf x < D.N by omega]
    have hsub_int : ∀ z : Fin D.N, ∃ lo hi : ℕ, ∀ x : Fin D.N,
        NH.F.IsAncestor z x ↔ lo ≤ (fPre x).val ∧ (fPre x).val < hi := by
      intro z
      obtain ⟨pre, suff, heq⟩ := hfFull_s.2.2.1 z
      rw [← hfOrder_eq] at heq
      refine ⟨pre.length, pre.length + (forestSubtreeOrder fCh D.N z).length, fun x => ?_⟩
      rw [hfPre_val x]
      have hmem_sub : x ∈ forestSubtreeOrder fCh D.N z ↔ NH.F.IsAncestor z x :=
        forestSubtreeOrder_mem NH.F fCh hfCh_s.2.1 D.N z x (by omega)
      constructor
      · intro ha; exact idxOf_eq_of_slice heq hfOrder_nd x (hmem_sub.mpr ha)
      · rintro ⟨h1, h2⟩
        exact hmem_sub.mp (mem_of_idxOf_in_slice heq (hfOrder_perm.mem_iff.mpr (List.mem_finRange x)) h1 h2)
    have hfRD_eq : fRootDist = fRootDistSpec NH :=
      (computeFRootDist_spec NH fOrder hfOrder_perm hfOrder_par).1
    have hhCh_s := buildForestChildren_spec NH.forest
    have hhFull_s := forestFullOrder_spec NH.forest NH.rootOrder hCh
      NH.rootOrder_nodup NH.rootOrder_mem hhCh_s.1 hhCh_s.2.1
    have hhDfs_s := forestDfsOrder_spec NH.rootOrder hCh
    have hhOrder_eq : hOrder = forestFullOrder NH.rootOrder hCh := hhDfs_s.1
    have hrevH_eq : revHOrder = hOrder.reverse := rfl
    have hprov_s := computeProvRep_spec NH hN hCh hhCh_s.2.1 hOrder
      (hhOrder_eq ▸ hhFull_s.2.1) (hhOrder_eq ▸ hhFull_s.2.2.2)
    have hsc_s := buildSortedChildren_spec NH fPre provRep
    have hla_s := classifyLightArcs_spec NH hIdx
    have hol_s := buildSortedOutLight_spec NH fPre lightArcs
    have hst_s := computeCyclicStarts_spec NH fPre provRep lightArcs hla_s.2.1 outLight
      hol_s.1 hol_s.2.1 hol_s.2.2.1
    have hoa_s := buildOutArrays_spec NH outLight
    have hol_good : ∀ c a, a ∈ outLight c →
        NH.isInternal a.X = true ∧ NH.forest.parent a.c1 = some a.X ∧
        NH.forest.parent a.c2 = some a.X ∧ a.c1 ≠ a.c2 ∧ a.c1 = c ∧
        NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
        NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu a.X := by
      intro c a ha
      obtain ⟨ham, hc1⟩ := (hol_s.1 c a).mp ha
      have hg := hla_s.2.2.1 a ham
      exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hc1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩
    have hol_complete : ∀ (X c1 c2 : Fin NH.K) (e : Fin D.M),
        NH.isInternal X = true → NH.forest.parent c1 = some X → NH.forest.parent c2 = some X →
        c1 ≠ c2 → NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
        NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) → D.len e < NH.nu X →
        ∃ a ∈ outLight c1, a.X = X ∧ a.c1 = c1 ∧ a.c2 = c2 ∧ a.e = e := by
      intro X c1 c2 e hI hp1 hp2 hne ha1 ha2 hlt
      obtain ⟨a, ha, hX, hc1, hc2, he⟩ := hla_s.2.2.2.1 X c1 c2 e hI hp1 hp2 hne ha1 ha2 hlt
      exact ⟨a, (hol_s.1 c1 a).mpr ⟨ha, hc1⟩, hX, hc1, hc2, he⟩
    have hdfs_s := runAllChildDFS_spec NH fIdx fPre hsub_int sortedCh hsc_s.1 hsc_s.2.1
      provRep hsc_s.2.2.1 (by dsimp only [provRep]; rw [hrevH_eq]; exact hprov_s.1)
      (by dsimp only [provRep]; rw [hrevH_eq]; exact hprov_s.2.1)
      outLight hol_good hol_complete hol_s.2.1 outArrs.1 outArrs.2 hoa_s.1 hoa_s.2.1
      starts.1 hst_s.1 starts.2 (fun c a ha => hst_s.2.1 a ((hol_s.1 c a).mp ha).1)
    have hdfs_eq : dfsRes = (runAllChildDFS NH fIdx (fRootDistSpec NH) sortedCh provRep outArrs.1 outArrs.2 starts.1 starts.2).val := by
      dsimp only [dfsRes]; rw [hfRD_eq]
    have hch_nd : ∀ X, (dfsRes.1 X).Nodup := by rw [hdfs_eq]; exact hdfs_s.1
    have hch_mem : ∀ X c, c ∈ dfsRes.1 X ↔ NH.forest.parent c = some X := by rw [hdfs_eq]; exact hdfs_s.2.1
    have hlay_s := buildLeafLayout_spec NH hN dfsRes.1 hch_nd hch_mem
    have hgap_sum : (∑ X ∈ Finset.univ.filter (fun X : Fin NH.K => NH.isInternal X = true),
        (∑ t ∈ Finset.range ((dfsRes.1 X).length - 1), dfsRes.2.2 X t) / NH.nu X) ≤
        28 * NH.c0 * (D.N : ℝ) :=
      sum_gaps_div_nu_bound NH dfsRes.1 hch_nd hch_mem dfsRes.2.2 (by rw [hdfs_eq]; exact hdfs_s.2.2.2.2.2.2.2.1)
    exact
      { toNormalizedHierarchy := NH
        childOrder := dfsRes.1
        childOrder_nodup := hch_nd
        childOrder_mem := hch_mem
        childOrder_topo := by rw [hdfs_eq]; exact hdfs_s.2.2.1
        rep := dfsRes.2.1
        rep_below := by rw [hdfs_eq]; exact hdfs_s.2.2.2.1
        rep_leaf := by rw [hdfs_eq]; exact hdfs_s.2.2.2.2.1
        gap := dfsRes.2.2
        gap_nonneg := by rw [hdfs_eq]; exact hdfs_s.2.2.2.2.2.1
        gap_certified := by rw [hdfs_eq]; exact hdfs_s.2.2.2.2.2.2.1
        tour_len_le := by rw [hdfs_eq]; exact hdfs_s.2.2.2.2.2.2.2.1
        sum_gaps_div_nu_le := hgap_sum
        leafPos := layout.1
        posLeaf := layout.2.1
        leafPos_posLeaf := hlay_s.1
        posLeaf_leafPos := hlay_s.2.1
        leafLo := layout.2.2.1
        leafHi := layout.2.2.2
        leafInterval_bounds := hlay_s.2.2.1
        leafInterval_mem := hlay_s.2.2.2.1
        leafInterval_leaf := hlay_s.2.2.2.2.1
        leafInterval_children := hlay_s.2.2.2.2.2.1 }

private def childOrderBindWith {α β : Type} (run : Comp α)
    (next : (a : α) → a=run.val → Comp β) : Comp β :=
  let rest:=next run.val rfl
  ⟨rest.val,run.trace++rest.trace⟩

@[simp] private theorem childOrderBindWith_val {α β : Type} (run : Comp α)
    (next : (a : α) → a=run.val → Comp β) :
    (childOrderBindWith run next).val=(next run.val rfl).val :=rfl

@[simp] private theorem childOrderBindWith_cost {α β : Type} (run : Comp α)
    (next : (a : α) → a=run.val → Comp β) :
    (childOrderBindWith run next).cost=run.cost+(next run.val rfl).cost :=List.length_append

/-- Only the returned DFS and layout tables supply computational fields.
The reference assembly appears solely in erased equality certificates. -/
private noncomputable def assembleOrderedNormalizedRetained {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) (hN : 0<D.N)
    (dfs : (Fin NH.K → List (Fin NH.K)) × (Fin NH.K → Fin D.N) × (Fin NH.K → ℕ → ℝ))
    (layout : (Fin D.N → Fin D.N) × (Fin D.N → Fin D.N) × (Fin NH.K → ℕ) × (Fin NH.K → ℕ))
    (hdfs : dfs=((assembleOrderedNormalized NH hN).childOrder,
      (assembleOrderedNormalized NH hN).rep,(assembleOrderedNormalized NH hN).gap))
    (hlayout : layout=((assembleOrderedNormalized NH hN).leafPos,
      (assembleOrderedNormalized NH hN).posLeaf,(assembleOrderedNormalized NH hN).leafLo,
      (assembleOrderedNormalized NH hN).leafHi)) : OrderedNormalizedHierarchy D := {
  toNormalizedHierarchy:=NH
  childOrder:=dfs.1
  rep:=dfs.2.1
  gap:=dfs.2.2
  leafPos:=layout.1
  posLeaf:=layout.2.1
  leafLo:=layout.2.2.1
  leafHi:=layout.2.2.2
  childOrder_nodup:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).childOrder_nodup
  childOrder_mem:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).childOrder_mem
  childOrder_topo:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).childOrder_topo
  rep_below:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).rep_below
  rep_leaf:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).rep_leaf
  gap_nonneg:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).gap_nonneg
  gap_certified:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).gap_certified
  tour_len_le:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).tour_len_le
  sum_gaps_div_nu_le:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).sum_gaps_div_nu_le
  leafPos_posLeaf:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).leafPos_posLeaf
  posLeaf_leafPos:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).posLeaf_leafPos
  leafInterval_bounds:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).leafInterval_bounds
  leafInterval_mem:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).leafInterval_mem
  leafInterval_leaf:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).leafInterval_leaf
  leafInterval_children:=by cases hdfs;cases hlayout;exact (assembleOrderedNormalized NH hN).leafInterval_children
}

/-- **Lemma 4.4 (`lem:tour`) & Lemma 4.5 (`lem:gaps`)**:
Compute topological child orders, final representatives, bidirectional physical gap certificates,
and the hierarchy-leaf DFS layout in `O(M + N)` ops. -/
noncomputable def orderChildren {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : Comp (OrderedNormalizedHierarchy D) :=
  if hN0 : D.N = 0 then
    have hK0 : NH.K = 0 := by have := NH.K_le; omega
    Comp.pure
      { toNormalizedHierarchy := NH
        childOrder := fun X => Fin.elim0 (hK0 ▸ X)
        childOrder_nodup := fun X => Fin.elim0 (hK0 ▸ X)
        childOrder_mem := fun X => Fin.elim0 (hK0 ▸ X)
        childOrder_topo := fun X => Fin.elim0 (hK0 ▸ X)
        rep := fun c => Fin.elim0 (hK0 ▸ c)
        rep_below := fun c => Fin.elim0 (hK0 ▸ c)
        rep_leaf := fun x => Fin.elim0 (hN0 ▸ x)
        gap := fun X => Fin.elim0 (hK0 ▸ X)
        gap_nonneg := fun X => Fin.elim0 (hK0 ▸ X)
        gap_certified := fun X => Fin.elim0 (hK0 ▸ X)
        tour_len_le := fun X => Fin.elim0 (hK0 ▸ X)
        sum_gaps_div_nu_le := by
          rw [Finset.sum_eq_zero (fun X _ => Fin.elim0 (hK0 ▸ X))]
          have := NH.c0_ge_one; positivity
        leafPos := fun x => Fin.elim0 (hN0 ▸ x)
        posLeaf := fun x => Fin.elim0 (hN0 ▸ x)
        leafPos_posLeaf := fun x => Fin.elim0 (hN0 ▸ x)
        posLeaf_leafPos := fun x => Fin.elim0 (hN0 ▸ x)
        leafLo := fun u => Fin.elim0 (hK0 ▸ u)
        leafHi := fun u => Fin.elim0 (hK0 ▸ u)
        leafInterval_bounds := fun u => Fin.elim0 (hK0 ▸ u)
        leafInterval_mem := fun u => Fin.elim0 (hK0 ▸ u)
        leafInterval_leaf := fun x => Fin.elim0 (hN0 ▸ x)
        leafInterval_children := fun X => Fin.elim0 (hK0 ▸ X) }
  else
    have hN : 0 < D.N := Nat.pos_of_ne_zero hN0
    childOrderBindWith (buildTreeQueries NH.F) fun fIdx h_fIdx =>
    childOrderBindWith (buildTreeQueries NH.forest) fun hIdx h_hIdx =>
    childOrderBindWith (buildForestChildren NH.F) fun fCh h_fCh =>
    childOrderBindWith (Comp.emitN .arrayRead D.N ((List.finRange D.N).filter (fun x => decide (NH.F.parent x = none)))) fun fRoots h_fRoots =>
    childOrderBindWith (forestDfsOrder fRoots fCh) fun fOrder h_fOrder =>
    childOrderBindWith (buildPosMap (fun _ => 0) 0 fOrder) fun fPreNat h_fPreNat =>
      let fPre := mkFPre hN fPreNat
    childOrderBindWith (computeFRootDist NH fOrder) fun fRootDist h_fRootDist =>
    childOrderBindWith (buildForestChildren NH.forest) fun hCh h_hCh =>
    childOrderBindWith (forestDfsOrder NH.rootOrder hCh) fun hOrder h_hOrder =>
    childOrderBindWith (reverseComp hOrder) fun revHOrder h_revHOrder =>
    childOrderBindWith (computeProvRep NH hN hCh revHOrder) fun provRep h_provRep =>
    childOrderBindWith (buildSortedChildren NH fPre provRep) fun sortedCh h_sortedCh =>
    childOrderBindWith (classifyLightArcs NH hIdx) fun lightArcs h_lightArcs =>
    childOrderBindWith (buildSortedOutLight NH fPre lightArcs) fun outLight h_outLight =>
    childOrderBindWith (computeCyclicStarts NH fPre provRep lightArcs outLight) fun starts h_starts =>
    childOrderBindWith (buildOutArrays NH outLight) fun outArrs h_outArrs =>
    childOrderBindWith (runAllChildDFS NH fIdx fRootDist sortedCh provRep outArrs.1 outArrs.2 starts.1 starts.2) fun dfsRes h_dfsRes =>
    childOrderBindWith (buildLeafLayout NH hN dfsRes.1) fun layout h_layout =>
    have hdfs : dfsRes=((assembleOrderedNormalized NH hN).childOrder,
        (assembleOrderedNormalized NH hN).rep,(assembleOrderedNormalized NH hN).gap) :=by
      subst fIdx hIdx fCh fRoots fOrder fPreNat fRootDist hCh hOrder revHOrder provRep sortedCh lightArcs outLight starts outArrs dfsRes
      rfl
    have hlay : layout=((assembleOrderedNormalized NH hN).leafPos,
        (assembleOrderedNormalized NH hN).posLeaf,(assembleOrderedNormalized NH hN).leafLo,
        (assembleOrderedNormalized NH hN).leafHi) :=by
      subst fIdx hIdx fCh fRoots fOrder fPreNat fRootDist hCh hOrder revHOrder provRep sortedCh lightArcs outLight starts outArrs dfsRes layout
      rfl
    Comp.pure (assembleOrderedNormalizedRetained NH hN dfsRes layout hdfs hlay)

set_option maxHeartbeats 2000000 in
/-- Counting-sort and adjacency-copy passes already pay for depth-cache preparation. -/
theorem orderChildren_cost_ge {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) : 28*D.N≤(orderChildren NH).cost := by
  by_cases hN0 : D.N=0
  · simp only [hN0,Nat.mul_zero,Nat.zero_le]
  · have hN : 0<D.N := Nat.pos_of_ne_zero hN0
    have hNK : D.N≤NH.K := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective NH.leaf NH.leaf_inj
    unfold orderChildren
    simp only [hN0, ↓reduceDIte, Comp.bind_cost', childOrderBindWith_cost, Comp.emitN_cost, Comp.pure_cost, add_zero]
    simp only [Comp.emitN_val]
    set fIdx := (buildTreeQueries NH.F).val
    set hIdx := (buildTreeQueries NH.forest).val
    set fCh := (buildForestChildren NH.F).val
    set fRoots := (List.finRange D.N).filter (fun x => decide (NH.F.parent x = none))
    set fOrder := (forestDfsOrder fRoots fCh).val
    set fPreNat := (buildPosMap (fun _ => 0) 0 fOrder).val
    set fPre := mkFPre hN fPreNat
    set fRootDist := (computeFRootDist NH fOrder).val
    set hCh := (buildForestChildren NH.forest).val
    set hOrder := (forestDfsOrder NH.rootOrder hCh).val
    set revHOrder := (reverseComp hOrder).val
    set provRep := (computeProvRep NH hN hCh revHOrder).val
    set sortedCh := (buildSortedChildren NH fPre provRep).val
    set lightArcs := (classifyLightArcs NH hIdx).val
    set outLight := (buildSortedOutLight NH fPre lightArcs).val
    set starts := (computeCyclicStarts NH fPre provRep lightArcs outLight).val
    set outArrs := (buildOutArrays NH outLight).val
    set dfsRes := (runAllChildDFS NH fIdx fRootDist sortedCh provRep outArrs.1 outArrs.2 starts.1 starts.2).val
    have hchildren : 5*D.N+7*NH.K≤(buildSortedChildren NH fPre provRep).cost := by
      unfold buildSortedChildren
      simp only [Comp.bind_cost',countingSort_cost_eq,List.length_finRange]
      omega
    have hout : 5*D.N≤(buildSortedOutLight NH fPre lightArcs).cost := by
      unfold buildSortedOutLight
      simp only [Comp.bind_cost',countingSort_cost_eq]
      omega
    have hstarts : 5*D.N+5*NH.K≤(computeCyclicStarts NH fPre provRep lightArcs outLight).cost := by
      unfold computeCyclicStarts
      simp only [Comp.bind_cost',countingSort_cost_eq]
      omega
    have harrays : 2*NH.K≤(buildOutArrays NH outLight).cost := by
      have h := (buildOutArrays_spec NH outLight).2.2
      omega

    omega

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.5 (`lem:gaps`) Cost Bound**: `orderChildren NH` runs in `O(M + N)` ops! -/
theorem orderChildren_cost_le_sharp {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    (orderChildren NH).cost ≤ 5900 * treeQueryOverhead * (D.M + D.N) := by
  have hκpos := treeQueryOverhead_pos
  by_cases hN0 : D.N = 0
  · simp [orderChildren, hN0]
  · have hN : 0 < D.N := Nat.pos_of_ne_zero hN0
    have hK2N : NH.K ≤ 2 * D.N := NH.K_le
    unfold orderChildren
    simp only [hN0, ↓reduceDIte, Comp.bind_cost', childOrderBindWith_cost, Comp.emitN_cost, Comp.pure_cost, add_zero]
    simp only [Comp.emitN_val]
    set fIdx := (buildTreeQueries NH.F).val
    set hIdx := (buildTreeQueries NH.forest).val
    set fCh := (buildForestChildren NH.F).val
    set fRoots := (List.finRange D.N).filter (fun x => decide (NH.F.parent x = none))
    set fOrder := (forestDfsOrder fRoots fCh).val
    set fPreNat := (buildPosMap (fun _ => 0) 0 fOrder).val
    set fPre := mkFPre hN fPreNat
    set fRootDist := (computeFRootDist NH fOrder).val
    set hCh := (buildForestChildren NH.forest).val
    set hOrder := (forestDfsOrder NH.rootOrder hCh).val
    set revHOrder := (reverseComp hOrder).val
    set provRep := (computeProvRep NH hN hCh revHOrder).val
    set sortedCh := (buildSortedChildren NH fPre provRep).val
    set lightArcs := (classifyLightArcs NH hIdx).val
    set outLight := (buildSortedOutLight NH fPre lightArcs).val
    set starts := (computeCyclicStarts NH fPre provRep lightArcs outLight).val
    set outArrs := (buildOutArrays NH outLight).val
    set dfsRes := (runAllChildDFS NH fIdx fRootDist sortedCh provRep outArrs.1 outArrs.2 starts.1 starts.2).val
    -- Individual step cost bounds:
    have c1 : (buildTreeQueries NH.F).cost ≤ 1100 * treeQueryOverhead * (D.N + 1) := buildTreeQueries_cost_le NH.F
    have c2 : (buildTreeQueries NH.forest).cost ≤ 1100 * treeQueryOverhead * (NH.K + 1) := buildTreeQueries_cost_le NH.forest
    have hfCh_s := buildForestChildren_spec NH.F
    have c3 : (buildForestChildren NH.F).cost ≤ 7 * D.N + 1 := hfCh_s.2.2.2
    have hfRoots_nd : fRoots.Nodup := (List.nodup_finRange D.N).filter _
    have hfRoots_mem : ∀ r, r ∈ fRoots ↔ NH.F.parent r = none := fun r => by simp [fRoots, List.mem_finRange]
    have hfFull_s := forestFullOrder_spec NH.F fRoots fCh hfRoots_nd hfRoots_mem hfCh_s.1 hfCh_s.2.1
    have hfDfs_s := forestDfsOrder_spec fRoots fCh
    have hfOrder_eq : fOrder = forestFullOrder fRoots fCh := hfDfs_s.1
    have hfOrder_perm : fOrder.Perm (List.finRange D.N) := hfOrder_eq ▸ hfFull_s.2.1
    have hfOrder_nd : fOrder.Nodup := hfOrder_eq ▸ hfFull_s.1
    have hfOrder_par : ∀ x p, NH.F.parent x = some p → fOrder.idxOf p < fOrder.idxOf x :=
      hfOrder_eq ▸ hfFull_s.2.2.2
    have c4 : (forestDfsOrder fRoots fCh).cost ≤ 8 * D.N + 1 := by
      simpa only [← hfOrder_eq, hfOrder_perm.length_eq, List.length_finRange] using hfDfs_s.2
    have c5 : (buildPosMap (fun _ => 0) 0 fOrder).cost ≤ D.N := by
      rw [(buildPosMap_spec _ _ _ hfOrder_nd).2.2, hfOrder_perm.length_eq, List.length_finRange]
    have hfRD_s := computeFRootDist_spec NH fOrder hfOrder_perm hfOrder_par
    have c6 : (computeFRootDist NH fOrder).cost ≤ 8 * D.N + 1 := hfRD_s.2
    have hhCh_s := buildForestChildren_spec NH.forest
    have c7 : (buildForestChildren NH.forest).cost ≤ 7 * NH.K + 1 := hhCh_s.2.2.2
    have hhFull_s := forestFullOrder_spec NH.forest NH.rootOrder hCh
      NH.rootOrder_nodup NH.rootOrder_mem hhCh_s.1 hhCh_s.2.1
    have hhDfs_s := forestDfsOrder_spec NH.rootOrder hCh
    have hhOrder_eq : hOrder = forestFullOrder NH.rootOrder hCh := hhDfs_s.1
    have hhOrder_perm : hOrder.Perm (List.finRange NH.K) := hhOrder_eq ▸ hhFull_s.2.1
    have c8 : (forestDfsOrder NH.rootOrder hCh).cost ≤ 8 * NH.K + 1 := by
      simpa only [← hhOrder_eq, hhOrder_perm.length_eq, List.length_finRange] using hhDfs_s.2
    have c9 : (reverseComp hOrder).cost = NH.K := by
      simp [reverseComp, hhOrder_perm.length_eq, List.length_finRange]
    have hrevH_eq : revHOrder = hOrder.reverse := rfl
    have hprov_s := computeProvRep_spec NH hN hCh hhCh_s.2.1 hOrder hhOrder_perm (hhOrder_eq ▸ hhFull_s.2.2.2)
    have c10 : (computeProvRep NH hN hCh revHOrder).cost ≤ 6 * D.N + 7 * NH.K + 2 := by
      rw [hrevH_eq]; exact hprov_s.2.2
    have hsc_s := buildSortedChildren_spec NH fPre provRep
    have c11 : (buildSortedChildren NH fPre provRep).cost ≤ 15 * NH.K + 7 * D.N + 1 := hsc_s.2.2.2
    have hla_s := classifyLightArcs_spec NH hIdx
    have hla_len : lightArcs.length ≤ D.M := hla_s.1
    have c12 : (classifyLightArcs NH hIdx).cost ≤ (55 * treeQueryOverhead + 5) * D.M + 1 := hla_s.2.2.2.2
    have hol_s := buildSortedOutLight_spec NH fPre lightArcs
    have c13 : (buildSortedOutLight NH fPre lightArcs).cost ≤ 15 * D.M + 7 * D.N + 1 := by
      have := hol_s.2.2.2; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    have hst_s := computeCyclicStarts_spec NH fPre provRep lightArcs hla_s.2.1 outLight
      hol_s.1 hol_s.2.1 hol_s.2.2.1
    have c14 : (computeCyclicStarts NH fPre provRep lightArcs outLight).cost ≤ 60 * NH.K + 85 * D.M + 10 * D.N + 4 := by
      have := hst_s.2.2; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    have hoa_s := buildOutArrays_spec NH outLight
    have c15 : (buildOutArrays NH outLight).cost ≤ 7 * NH.K + D.M + 1 := by
      have := hoa_s.2.2; rw [hol_s.2.2.1] at this; first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    -- Subtree interval property for `runAllChildDFS_spec`:
    have hfPre_val : ∀ x : Fin D.N, (fPre x).val = fOrder.idxOf x := by
      intro x
      have hx_m : x ∈ fOrder := hfOrder_perm.mem_iff.mpr (List.mem_finRange x)
      have hlt : fOrder.idxOf x < fOrder.length := List.idxOf_lt_length_iff.mpr hx_m
      have hlen : fOrder.length = D.N := by rw [hfOrder_perm.length_eq, List.length_finRange]
      have hnat : fPreNat x = fOrder.idxOf x := by
        have h := (buildPosMap_spec (fun _ => 0) 0 fOrder hfOrder_nd).1 (fOrder.idxOf x) hlt
        rw [List.getElem_idxOf hlt, zero_add] at h; exact h
      dsimp only [fPre, mkFPre]; rw [hnat]; simp [show fOrder.idxOf x < D.N by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])]
    have hsub_int : ∀ z : Fin D.N, ∃ lo hi : ℕ, ∀ x : Fin D.N,
        NH.F.IsAncestor z x ↔ lo ≤ (fPre x).val ∧ (fPre x).val < hi := by
      intro z
      obtain ⟨pre, suff, heq⟩ := hfFull_s.2.2.1 z
      rw [← hfOrder_eq] at heq
      refine ⟨pre.length, pre.length + (forestSubtreeOrder fCh D.N z).length, fun x => ?_⟩
      rw [hfPre_val x]
      have hmem_sub : x ∈ forestSubtreeOrder fCh D.N z ↔ NH.F.IsAncestor z x :=
        forestSubtreeOrder_mem NH.F fCh hfCh_s.2.1 D.N z x (by first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos]))
      constructor
      · intro ha; exact idxOf_eq_of_slice heq hfOrder_nd x (hmem_sub.mpr ha)
      · rintro ⟨h1, h2⟩
        exact hmem_sub.mp (mem_of_idxOf_in_slice heq (hfOrder_perm.mem_iff.mpr (List.mem_finRange x)) h1 h2)
    have hol_good : ∀ c a, a ∈ outLight c →
        NH.isInternal a.X = true ∧ NH.forest.parent a.c1 = some a.X ∧
        NH.forest.parent a.c2 = some a.X ∧ a.c1 ≠ a.c2 ∧ a.c1 = c ∧
        NH.forest.IsAncestor a.c1 (NH.leaf (D.src a.e)) ∧
        NH.forest.IsAncestor a.c2 (NH.leaf (D.dst a.e)) ∧ D.len a.e < NH.nu a.X := by
      intro c a ha
      obtain ⟨ham, hc1⟩ := (hol_s.1 c a).mp ha
      have hg := hla_s.2.2.1 a ham
      exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hc1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2⟩
    have hol_complete : ∀ (X c1 c2 : Fin NH.K) (e : Fin D.M),
        NH.isInternal X = true → NH.forest.parent c1 = some X → NH.forest.parent c2 = some X →
        c1 ≠ c2 → NH.forest.IsAncestor c1 (NH.leaf (D.src e)) →
        NH.forest.IsAncestor c2 (NH.leaf (D.dst e)) → D.len e < NH.nu X →
        ∃ a ∈ outLight c1, a.X = X ∧ a.c1 = c1 ∧ a.c2 = c2 ∧ a.e = e := by
      intro X c1 c2 e hI hp1 hp2 hne ha1 ha2 hlt
      obtain ⟨a, ha, hX, hc1, hc2, he⟩ := hla_s.2.2.2.1 X c1 c2 e hI hp1 hp2 hne ha1 ha2 hlt
      exact ⟨a, (hol_s.1 c1 a).mpr ⟨ha, hc1⟩, hX, hc1, hc2, he⟩
    have hdfs_s := runAllChildDFS_spec NH fIdx fPre hsub_int sortedCh hsc_s.1 hsc_s.2.1
      provRep hsc_s.2.2.1 (by dsimp only [provRep]; rw [hrevH_eq]; exact hprov_s.1)
      (by dsimp only [provRep]; rw [hrevH_eq]; exact hprov_s.2.1)
      outLight hol_good hol_complete hol_s.2.1 outArrs.1 outArrs.2 hoa_s.1 hoa_s.2.1
      starts.1 hst_s.1 starts.2 (fun c a ha => hst_s.2.1 a ((hol_s.1 c a).mp ha).1)
    have hsum_sc : (∑ X : Fin NH.K, (sortedCh X).length) ≤ NH.K := by
      have hcard : ∀ X : Fin NH.K, (sortedCh X).length =
          (Finset.univ.filter fun c : Fin NH.K => NH.forest.parent c = some X).card := by
        intro X
        rw [← List.toFinset_card_of_nodup (hsc_s.1 X)]
        congr 1; ext c; simp [hsc_s.2.1]
      simp_rw [hcard]
      have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin NH.K)) : Set (Fin NH.K))
          (fun X => Finset.univ.filter fun c : Fin NH.K => NH.forest.parent c = some X) := by
        intro X1 _ X2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c h1 h2
        have hp1 := (Finset.mem_filter.mp h1).2; have hp2 := (Finset.mem_filter.mp h2).2
        rw [hp1] at hp2; exact hne (Option.some.inj hp2)
      rw [← Finset.card_biUnion hpair]
      calc _ ≤ (Finset.univ : Finset (Fin NH.K)).card := Finset.card_le_univ _
        _ = NH.K := by simp
    have hfRD_eq : fRootDist = fRootDistSpec NH := hfRD_s.1
    have c16 : (runAllChildDFS NH fIdx fRootDist sortedCh provRep outArrs.1 outArrs.2 starts.1 starts.2).cost ≤
        78 * treeQueryOverhead * NH.K + 35 * treeQueryOverhead * D.M + 1 := by
      have h1 := hdfs_s.2.2.2.2.2.2.2.2
      rw [← hfRD_eq, hol_s.2.2.1] at h1
      first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *; omega) | (set_option maxHeartbeats 20000 in nlinarith [treeQueryOverhead_pos])
    have hch_nd : ∀ X, (dfsRes.1 X).Nodup := by
      dsimp only [dfsRes]; rw [hfRD_eq]; exact hdfs_s.1
    have hch_mem : ∀ X c, c ∈ dfsRes.1 X ↔ NH.forest.parent c = some X := by
      dsimp only [dfsRes]; rw [hfRD_eq]; exact hdfs_s.2.1
    have c17 : (buildLeafLayout NH hN dfsRes.1).cost ≤ 6 * D.N + 24 * NH.K + 4 :=
      (buildLeafLayout_spec NH hN dfsRes.1 hch_nd hch_mem).2.2.2.2.2.2

    have hκK : treeQueryOverhead * NH.K ≤ 2*(treeQueryOverhead*D.N) := by
      calc treeQueryOverhead * NH.K ≤ treeQueryOverhead * (2*D.N) := Nat.mul_le_mul_left _ hK2N
           _ = 2*(treeQueryOverhead*D.N) := by ring
    have hκN : treeQueryOverhead ≤ treeQueryOverhead * D.N := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left treeQueryOverhead hN
    have hκten : 10 ≤ treeQueryOverhead := by norm_num [treeQueryOverhead]
    have hNscale : 10 * D.N ≤ treeQueryOverhead * D.N :=
      Nat.mul_le_mul_right D.N hκten
    have hMscale : 10 * D.M ≤ treeQueryOverhead * D.M :=
      Nat.mul_le_mul_right D.M hκten
    clear * - c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 hK2N hκK hκN hNscale hMscale
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at c1 c2 c12 c16 ⊢
    omega

/-- Public bound with room for the two returned forest-depth caches. -/
theorem orderChildren_cost_le {phys : Multigraph} {D : StateGraph phys}
    (NH : NormalizedHierarchy D) :
    (orderChildren NH).cost ≤ 6000 * treeQueryOverhead * (D.M+D.N) := by
  apply (orderChildren_cost_le_sharp NH).trans
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (treeQueryOverhead*(D.M+D.N)) (show 5900≤6000 by omega)

end SSSP.Evaluation

