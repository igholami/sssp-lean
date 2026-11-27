import SSSP.Auxiliary.OwnerSchedulerBound
import SSSP.Auxiliary.OwnerActivationConstructionCost

/-! Composition of the actual persistent owner scheduler and the scan copying
its emitted labels back to original vertices. Preprocessing is an explicit
computation, with its trace retained in the resulting computation. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
  (hmst : T.IsMST)

/-- Static scheduler data and certificates returned by preprocessing. The type
contains no distance solution or dynamically selected execution history. -/
structure CertifiedOwnerSchedulerInput where
  index : OwnerSchedulerIndex D cert hmst
  activations : OwnerActivationCertificate D cert hmst index
  c0_le : ∀ a, (index.bundle a).onh.c0 ≤ 2

/-- Execute the horizon scan and bucket writes, retaining their returned
activation array in the index and certifying the exact calendar coverage. -/
noncomputable def buildCertifiedOwnerSchedulerInput
    (index : OwnerSchedulerIndex D cert hmst)
    (calendar : OwnerActivationCalendarInput D cert hmst index)
    (hc0 : ∀ a, (index.bundle a).onh.c0 ≤ 2) :
    Comp (CertifiedOwnerSchedulerInput D cert hmst) :=
  let run := buildOwnerActivations D cert hmst index calendar
  { val :=
      { index := ownerIndexWithBuiltActivations D cert hmst index calendar
        activations := ownerIndexWithBuiltActivations_certificate D cert hmst index calendar
        c0_le := hc0 }
    trace := run.trace }

theorem buildCertifiedOwnerSchedulerInput_cost
    (index : OwnerSchedulerIndex D cert hmst)
    (calendar : OwnerActivationCalendarInput D cert hmst index)
    (hc0 : ∀ a, (index.bundle a).onh.c0 ≤ 2) :
    (buildCertifiedOwnerSchedulerInput D cert hmst index calendar hc0).cost ≤ 3196 * G.n :=
  buildOwnerActivations_cost D cert hmst index calendar

/-- Copy the actually returned auxiliary labels through a retained vertex map.
Each original vertex costs one projection read, one label read, one register
copy, and one output-array write. -/
noncomputable def copyOwnerCoordinateLabels
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (labels : Fin (auxGraph D cert).n → WithTop ℝ) :
    List (Fin G.n) → Comp (Fin G.n → ℝ)
  | [] => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
      Comp.emitN .arrayWrite G.n (fun _ => zero)
  | v :: rest =>
      Comp.bind (copyOwnerCoordinateLabels projection labels rest) fun out =>
      Comp.bind (Comp.emit .arrayRead (projection v)) fun auxiliaryVertex =>
      Comp.bind (Comp.emit .arrayRead (labels auxiliaryVertex)) fun label =>
      Comp.bind (Comp.emit .realCopy (label.untopD 0)) fun value =>
        Comp.emit .arrayWrite (Function.update out v value)

theorem copyOwnerCoordinateLabels_val
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (labels : Fin (auxGraph D cert).n → WithTop ℝ)
    (vs : List (Fin G.n)) (v : Fin G.n) (hv : v ∈ vs) :
    (copyOwnerCoordinateLabels D cert projection labels vs).val v =
      (labels (projection v)).untopD 0 := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
      simp only [copyOwnerCoordinateLabels, Comp.bind_val', Comp.emit_val]
      by_cases he : v = w
      · subst v; exact Function.update_self ..
      · rw [Function.update_of_ne he]
        exact ih ((List.mem_cons.mp hv).resolve_left he)

theorem copyOwnerCoordinateLabels_cost
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (labels : Fin (auxGraph D cert).n → WithTop ℝ)
    (vs : List (Fin G.n)) :
    (copyOwnerCoordinateLabels D cert projection labels vs).cost = G.n + 1 + 4 * vs.length := by
  induction vs with
  | nil => simp [copyOwnerCoordinateLabels, Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost]; omega
  | cons v vs ih =>
      simp only [copyOwnerCoordinateLabels, Comp.bind_cost', Comp.emit_cost, ih, List.length_cons]
      omega

/-- End-to-end owner coordinates from the actual preprocessing output. The
preprocessing trace, scheduler trace, and projection scan all contribute. -/
noncomputable def computeOwnerCoordinates
    (prepare : Comp (CertifiedOwnerSchedulerInput D cert hmst))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀ v, projection v = auxProj D v) :
    Comp {coordinate : Fin G.n → ℝ // ∀ v, coordinate v = J D cert v} :=
  Comp.bind prepare fun input =>
    let labels := ownerDistancesWithIndex D cert hmst input.index
    have hlabels : labels.val = fun v => (J_aux D cert v : WithTop ℝ) :=
      ownerDistancesWithIndex_correct D cert hmst input.index input.activations
    Comp.bind (⟨⟨labels.val, hlabels⟩, labels.trace⟩ :
      Comp {values : Fin (auxGraph D cert).n → WithTop ℝ //
        values = fun v => (J_aux D cert v : WithTop ℝ)}) fun actual =>
      let copies := copyOwnerCoordinateLabels D cert projection actual.val (List.finRange G.n)
      { val := ⟨copies.val, by
          intro v
          rw [copyOwnerCoordinateLabels_val D cert projection actual.val _ v (List.mem_finRange v),
            actual.property, projection_eq v]
          rfl⟩
        trace := copies.trace }

theorem computeOwnerCoordinates_cost
    (prepare : Comp (CertifiedOwnerSchedulerInput D cert hmst))
    (projection : Fin G.n → Fin (auxGraph D cert).n)
    (projection_eq : ∀ v, projection v = auxProj D v) :
    ((computeOwnerCoordinates D cert hmst prepare projection projection_eq).cost : ℝ) ≤
      (prepare.cost : ℝ) +
      200000000 * (treeQueryOverhead : ℝ) * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) +
      5 * (G.n : ℝ) + 1 := by
  have hs := ownerDistancesWithIndex_cost_le D cert hmst prepare.val.index
    prepare.val.activations prepare.val.c0_le
  unfold computeOwnerCoordinates
  simp only [Comp.bind_cost']
  change ((prepare.cost + ((ownerDistancesWithIndex D cert hmst prepare.val.index).cost +
    (copyOwnerCoordinateLabels D cert projection
      (ownerDistancesWithIndex D cert hmst prepare.val.index).val (List.finRange G.n)).cost) : ℕ) : ℝ) ≤ _
  rw [copyOwnerCoordinateLabels_cost,List.length_finRange]
  push_cast
  linarith

end SSSP.Auxiliary
