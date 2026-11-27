import SSSP.Primitives.GraphScaling
import SSSP.Local.OwnerRootValues

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Local SSSP.Outer
open scoped Classical

noncomputable def scaleTreeLabels {n : ℕ} (c : ℝ)
    (labels : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun v => c*labels.1 v,fun v => c*labels.2 v)

theorem treeRootValueStep_scale {n : ℕ} (parent : Fin n → Option (Fin n))
    (rawWeight scaledWeight : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ v, scaledWeight v = c*rawWeight v) (v : Fin n)
    (labels : (Fin n → ℝ) × (Fin n → ℝ)) :
    (SSSP.Outer.rootValueStep parent scaledWeight v (scaleTreeLabels c labels)).val =
      scaleTreeLabels c (SSSP.Outer.rootValueStep parent rawWeight v labels).val := by
  apply Prod.ext <;> funext z <;>
    cases hp : parent v <;> by_cases hz : z = v <;>
      simp [SSSP.Outer.rootValueStep,Comp.bind_val',Comp.emit_val,Comp.emitN_val,
        Comp.realAdd_val,Comp.realMax_val,scaleTreeLabels,Function.update_apply,
        hp,hz,hw,mul_add,mul_max_of_nonneg,hc]

theorem treeRootValueLoop_scale {n : ℕ} (parent : Fin n → Option (Fin n))
    (rawWeight scaledWeight : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ v, scaledWeight v = c*rawWeight v) (order : List (Fin n))
    (labels : (Fin n → ℝ) × (Fin n → ℝ)) :
    (SSSP.Outer.rootValueLoop parent scaledWeight order (scaleTreeLabels c labels)).val =
      scaleTreeLabels c (SSSP.Outer.rootValueLoop parent rawWeight order labels).val := by
  induction order generalizing labels with
  | nil => rfl
  | cons v vs ih =>
    simp only [SSSP.Outer.rootValueLoop,Comp.bind_val']
    rw [treeRootValueStep_scale parent rawWeight scaledWeight c hc hw]
    exact ih _

theorem scanTreeEdgeWeights_scale (G : Multigraph) (c : ℝ) (hc : 0 ≤ c)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m)) :
    (scanTreeEdgeWeights (scaledMultigraph G c hc) parent es).val =
      fun v => c*(scanTreeEdgeWeights G parent es).val v := by
  induction es with
  | nil => funext v; simp [scanTreeEdgeWeights,Comp.emitN_val]
  | cons e es ih =>
    rw [scanTreeEdgeWeights_step,scanTreeEdgeWeights_step]
    have ht : orientedTreeTarget (scaledMultigraph G c hc) parent e =
        orientedTreeTarget G parent e := by
      simp only [orientedTreeTarget,scaledMultigraph]
    rw [ht,ih]
    cases hp : orientedTreeTarget G parent e with
    | none => rfl
    | some v =>
      funext z
      by_cases hz : z = v <;> simp [Function.update_apply,hz,scaledMultigraph]

theorem computeOwnerRootValues_scale (G : Multigraph) (c : ℝ) (hc : 0 ≤ c)
    (parent : Fin G.n → Option (Fin G.n)) (es : List (Fin G.m))
    (rank : Fin G.n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    (computeOwnerRootValues (scaledMultigraph G c hc) parent es rank hrank).val =
      scaleTreeLabels c (computeOwnerRootValues G parent es rank hrank).val := by
  simp only [computeOwnerRootValues,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
  rw [scanTreeEdgeWeights_scale]
  have hz : scaleTreeLabels c ((fun (_ : Fin G.n) => 0),(fun _ => 0)) =
      ((fun _ => 0),(fun _ => 0)) := by
    apply Prod.ext <;> funext v <;> simp [scaleTreeLabels]
  conv_lhs => rw [← hz]
  apply treeRootValueLoop_scale parent _ _ c hc
  intro v; rfl

end SSSP.Primitives
