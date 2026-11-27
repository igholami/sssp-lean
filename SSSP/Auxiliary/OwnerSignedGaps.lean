import SSSP.Primitives.TreeQueries

/-! Companion registers for family tree gaps. A gap remains a pair of
nonnegative sums throughout the computation; subtraction occurs only in the
mathematical denotation and is never emitted as a real-register operation. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives

noncomputable def readSignedTreeGap {n : ℕ} {F : RootedForest n}
    (index : TreeQueryIndex F) (rootDistance : Fin n → ℝ) (u v : Fin n) :
    Comp Comp.SignedReal :=
  Comp.bind (index.queryLCA u v) fun ancestor =>
    match ancestor with
    | none => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
        Comp.emitN .arrayWrite 2 (zero, zero)
    | some c =>
        Comp.bind (Comp.emit .arrayRead (rootDistance u)) fun left =>
        Comp.bind (Comp.emit .arrayRead (rootDistance v)) fun right =>
        Comp.bind (Comp.emit .arrayRead (rootDistance c)) fun common =>
        Comp.bind (Comp.realAdd left right) fun positive =>
        Comp.bind (Comp.realAdd common common) fun negative =>
          Comp.emitN .arrayWrite 2 (positive, negative)

theorem readSignedTreeGap_val {n : ℕ} {F : RootedForest n}
    (index : TreeQueryIndex F) (rootDistance : Fin n → ℝ) (u v c : Fin n)
    (hc : F.lca u v = some c) :
    (readSignedTreeGap index rootDistance u v).val =
      (rootDistance u + rootDistance v, rootDistance c + rootDistance c) := by
  simp [readSignedTreeGap, Comp.bind_val', TreeQueryIndex.queryLCA_val, hc,
    Comp.emit_val, Comp.emitN_val, Comp.realAdd_val]

theorem readSignedTreeGap_denote {n : ℕ} {F : RootedForest n}
    (index : TreeQueryIndex F) (rootDistance : Fin n → ℝ) (u v c : Fin n)
    (hc : F.lca u v = some c) :
    (readSignedTreeGap index rootDistance u v).val.val =
      rootDistance u + rootDistance v - 2 * rootDistance c := by
  rw [readSignedTreeGap_val index rootDistance u v c hc]
  simp only [Comp.SignedReal.val]
  ring

theorem readSignedTreeGap_nonnegative_components {n : ℕ} {F : RootedForest n}
    (index : TreeQueryIndex F) (rootDistance : Fin n → ℝ)
    (hn : ∀ v, 0 ≤ rootDistance v) (u v : Fin n) :
    0 ≤ (readSignedTreeGap index rootDistance u v).val.1 ∧
      0 ≤ (readSignedTreeGap index rootDistance u v).val.2 := by
  unfold readSignedTreeGap
  simp only [Comp.bind_val', TreeQueryIndex.queryLCA_val]
  cases F.lca u v <;> simp [Comp.bind_val', Comp.emit_val, Comp.emitN_val,
    Comp.realAdd_val, add_nonneg, hn]

theorem readSignedTreeGap_cost {n : ℕ} {F : RootedForest n}
    (index : TreeQueryIndex F) (rootDistance : Fin n → ℝ) (u v : Fin n) :
    (readSignedTreeGap index rootDistance u v).cost ≤ 20 * treeQueryOverhead + 7 := by
  have hq := index.queryLCA_cost_le u v
  unfold readSignedTreeGap
  simp only [Comp.bind_cost', Comp.bind_val']
  cases (index.queryLCA u v).val <;>
    simp only [Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost, Comp.realAdd_cost] <;> omega

/-- Semantic adjacent distances, used only to state the array specification. -/
def adjacentGapValues {n : ℕ} (distance : Fin n → Fin n → ℝ) : List (Fin n) → List ℝ
  | [] => []
  | [_] => []
  | u :: v :: rest => distance u v :: adjacentGapValues distance (v :: rest)

theorem adjacentGapValues_length {n : ℕ} (distance : Fin n → Fin n → ℝ)
    (vertices : List (Fin n)) :
    (adjacentGapValues distance vertices).length = vertices.length - 1 := by
  induction vertices using List.twoStepInduction with
  | nil => rfl
  | singleton u => rfl
  | cons_cons u v rest _ ih =>
      simp only [adjacentGapValues, List.length_cons, ih v]
      omega

theorem adjacentGapValues_get {n : ℕ} (distance : Fin n → Fin n → ℝ)
    (vertices : List (Fin n)) (i : ℕ) (hi : i + 1 < vertices.length) :
    (adjacentGapValues distance vertices)[i]'(by rw [adjacentGapValues_length]; omega) =
      distance vertices[i] vertices[i + 1] := by
  induction vertices using List.twoStepInduction generalizing i with
  | nil => simp at hi
  | singleton u => simp only [List.length_cons, List.length_nil] at hi; omega
  | cons_cons u v rest _ ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hi' : i+1<(v::rest).length := by simp only [List.length_cons] at hi ⊢; omega
          have h := ih v i hi'
          have hrest : i<rest.length := by simp only [List.length_cons] at hi'; omega
          have hget : distance (v::rest)[i] (v::rest)[i+1] = distance (v::rest)[i] rest[i] := rfl
          exact h.trans hget

noncomputable def appendSignedGaps {n : ℕ}
    (query : Fin n → Fin n → Comp Comp.SignedReal) :
    List (Fin n) → Array Comp.SignedReal → Comp (Array Comp.SignedReal)
  | [], out => Comp.pure out
  | [_], out => Comp.pure out
  | u :: v :: rest, out =>
      Comp.bind (query u v) fun gap =>
      Comp.bind (Comp.emit .arrayWrite (out.push gap)) fun next =>
        appendSignedGaps query (v :: rest) next

theorem appendSignedGaps_denote {n : ℕ}
    (query : Fin n → Fin n → Comp Comp.SignedReal)
    (distance : Fin n → Fin n → ℝ)
    (hq : ∀ u v, (query u v).val.val = distance u v)
    (vertices : List (Fin n)) (out : Array Comp.SignedReal) :
    ((appendSignedGaps query vertices out).val.toList.map Comp.SignedReal.val) =
      out.toList.map Comp.SignedReal.val ++ adjacentGapValues distance vertices := by
  induction vertices using List.twoStepInduction generalizing out with
  | nil => simp [appendSignedGaps, adjacentGapValues]
  | singleton u => simp [appendSignedGaps, adjacentGapValues]
  | cons_cons u v rest _ ih =>
      simp [appendSignedGaps, Comp.bind_val', Comp.emit_val, ih v,
        adjacentGapValues, List.append_assoc, hq]

theorem appendSignedGaps_cost {n : ℕ}
    (query : Fin n → Fin n → Comp Comp.SignedReal) (Q : ℕ)
    (hq : ∀ u v, (query u v).cost ≤ Q)
    (vertices : List (Fin n)) (out : Array Comp.SignedReal) :
    (appendSignedGaps query vertices out).cost ≤ (Q + 1) * (vertices.length - 1) := by
  induction vertices using List.twoStepInduction generalizing out with
  | nil => simp [appendSignedGaps, Comp.pure_cost]
  | singleton u => simp [appendSignedGaps, Comp.pure_cost]
  | cons_cons u v rest _ ih =>
      have h := ih v (out.push (query u v).val)
      have hq' := hq u v
      simp only [appendSignedGaps, Comp.bind_cost', Comp.emit_cost, Comp.bind_val', Comp.emit_val,
        List.length_cons] at *
      simp only [Nat.add_sub_cancel] at h ⊢
      nlinarith

end SSSP.Auxiliary
