import SSSP.Primitives.ScaledDistanceRecovery

/-! Tight-edge recovery scans the retained scaled weight cache. Original
weights are then summed on the returned parent forest. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model SSSP.Local

noncomputable def readRetainedRecoveredWeight (G : Multigraph) {n m : ℕ} (hm : m=G.m)
    (edges : Fin n→Option (Fin n×Fin m)) (v : Fin n) : Comp ℝ :=
  Comp.bind (Comp.emit .arrayRead (edges v)) fun edge =>
    match edge with
    | none =>Comp.emit .realZero (0:ℝ)
    | some pe =>Comp.emit .arrayRead (G.w (Fin.cast hm pe.2))

@[simp] theorem readRetainedRecoveredWeight_reference (G : Multigraph)
    (edges : Fin G.n→Option (Fin G.n×Fin G.m)) :
    readRetainedRecoveredWeight G rfl edges=readRecoveredWeight G edges := by
  funext v
  cases h : edges v <;>
    simp [readRetainedRecoveredWeight,readRecoveredWeight,Comp.bind,Comp.emit,h]

noncomputable def recoverRetainedScaledDistances (G H : PosGraph) (hH : H=scaledPosGraph G 7)
    (s : Fin G.n) (labels : Fin H.n→ℝ) : Comp (Fin G.n→ℝ) :=
  let hn : H.n=G.n := by rw [hH]
  let hm : H.m=G.m := by rw [hH]
  let source : Fin H.n := Fin.cast hn.symm s
  let parents := buildTightParents H.toMultigraph source labels
  let rank := tightRecoveryRank H.toMultigraph source labels
  let order := buildParentOrder parents.val.1.parent rank.val rank.property
  let sums := buildRootValues parents.val.1.parent order.val
    (readRetainedRecoveredWeight G.toMultigraph hm parents.val.2) readZeroRoot
  let distances := extractRootDistances sums.val (List.finRange H.n)
  { val := fun v =>distances.val (Fin.cast hn.symm v)
    trace := parents.trace++order.trace++sums.trace++distances.trace }

 theorem recoverRetainedScaledDistances_reference (G : PosGraph) (s : Fin G.n)
    (labels : Fin G.n→ℝ) :
    recoverRetainedScaledDistances G (scaledPosGraph G 7) rfl s labels=
      recoverScaledDistances G 7 s labels := by
  unfold recoverRetainedScaledDistances recoverScaledDistances
  simp only [Fin.cast_refl,Fin.cast_eq_self,id_eq,readRetainedRecoveredWeight_reference]

 theorem recoverRetainedScaledDistances_cost (G H : PosGraph) (hH : H=scaledPosGraph G 7)
    (s : Fin G.n) (labels : Fin H.n→ℝ) :
    (recoverRetainedScaledDistances G H hH s labels).cost≤51*G.m+49*G.n+5 := by
  subst H
  rw [recoverRetainedScaledDistances_reference]
  exact recoverScaledDistances_cost G 7 s labels

 theorem recoverRetainedScaledDistances_correct (G H : PosGraph) (hH : H=scaledPosGraph G 7)
    (s : Fin G.n) (labels : Fin H.n→ℝ)
    (exactLabels : ∀v,(labels v : WithTop ℝ)=H.toMultigraph.dist
      (Fin.cast (by rw [hH] : G.n=H.n) s) v) :
    ∀v,((recoverRetainedScaledDistances G H hH s labels).val v : WithTop ℝ)=G.toMultigraph.dist s v := by
  subst H
  rw [recoverRetainedScaledDistances_reference]
  exact recoverScaledDistances_correct G 7 s labels exactLabels
end SSSP.Primitives
