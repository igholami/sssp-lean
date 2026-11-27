import SSSP.Local.RuntimeBaseWitnesses
import SSSP.Local.LocalPropagationTables
import SSSP.Outer.WitnessedStateArgminCorrectness
import SSSP.Primitives.ArgminOriginLookup

/-! Select the minimizing θ state in each runtime block, then follow its actual
B₀ macro-edge pointer. No attaining state or macro ID is chosen semantically. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

noncomputable def readRuntimePackedThreshold (input : PreparedRuntimeRadialGraph P)
    (values : LocalPropagationTables P) (v : Fin input.packing.arrays.inverse.size) :
    Comp {value : WithTop ℝ //value=theta P (input.packing.index.symm v)} := by
  let state:=Comp.emit .arrayRead (input.packing.index.symm v)
  let value:=Comp.emit .arrayRead (values.threshold state.val)
  exact {val:=⟨value.val,congrFun values.threshold_eq state.val⟩,trace:=state.trace++value.trace}

@[simp] theorem readRuntimePackedThreshold_cost (input : PreparedRuntimeRadialGraph P)
    (values : LocalPropagationTables P) (v : Fin input.packing.arrays.inverse.size) :
    (readRuntimePackedThreshold P input values v).cost=2 :=rfl

structure RuntimeAttachmentWitnesses (input : PreparedRuntimeRadialGraph P)
    (base : RuntimeBaseWitnesses P input) where
  threshold : Fin input.packing.arrays.inverse.size →WithTop ℝ
  threshold_eq : ∀v,threshold v=theta P (input.packing.index.symm v)
  minima : Fin input.partition.size →WitnessedMinimum (Fin input.packing.arrays.inverse.size)
  minima_eq : minima=(buildStateArgminTable input.partition.stateBlock threshold).val
  names : Fin input.partition.size →Option (ArgminOriginRecord input.packing.arrays.inverse.size G.m)
  names_eq : ∀B,names B=(lookupArgminOrigin minima base.base B).val

noncomputable def buildRuntimeAttachmentWitnesses (input : PreparedRuntimeRadialGraph P)
    (values : LocalPropagationTables P) (base : RuntimeBaseWitnesses P input) :
    Comp (RuntimeAttachmentWitnesses P input base) := by
  let rows:=buildDependentTable (readRuntimePackedThreshold P input values)
  let threshold:=fun v =>(rows.val v).val
  let minima:=buildStateArgminTable input.partition.stateBlock threshold
  let names:=buildArgminOriginTable minima.val base.base
  exact {
    val := {
      threshold:=threshold
      threshold_eq:=fun v =>(rows.val v).property
      minima:=minima.val
      minima_eq:=rfl
      names:=names.val.val
      names_eq:=names.val.property }
    trace:=rows.trace++minima.trace++names.trace }

theorem buildRuntimeAttachmentWitnesses_cost (input : PreparedRuntimeRadialGraph P)
    (values : LocalPropagationTables P) (base : RuntimeBaseWitnesses P input) :
    (buildRuntimeAttachmentWitnesses P input values base).cost ≤
      30*input.packing.arrays.inverse.size+11*input.partition.size+1 := by
  let rows:=buildDependentTable (readRuntimePackedThreshold P input values)
  let threshold:=fun v =>(rows.val v).val
  let minima:=buildStateArgminTable input.partition.stateBlock threshold
  let names:=buildArgminOriginTable minima.val base.base
  have hr : rows.cost=4*input.packing.arrays.inverse.size :=by
    rw [buildDependentTable_cost]
    simp only [readRuntimePackedThreshold_cost,List.map_const',List.length_finRange,
      List.sum_replicate,smul_eq_mul]
    omega
  have hm:=buildStateArgminTable_cost input.partition.stateBlock threshold
  have hn:=buildArgminOriginTable_cost minima.val base.base
  change minima.cost ≤ _ at hm
  change names.cost ≤ _ at hn
  unfold buildRuntimeAttachmentWitnesses
  simp only [Comp.cost,List.length_append]
  change rows.cost+minima.cost+names.cost ≤ _
  omega

namespace RuntimeAttachmentWitnesses
variable {P} {input : PreparedRuntimeRadialGraph P} {base : RuntimeBaseWitnesses P input}
    (data : RuntimeAttachmentWitnesses P input base)

theorem found (B : Fin input.partition.size) (value : ℝ)
    (state : Fin input.packing.arrays.inverse.size) (weight : ℝ) (id : Fin G.m)
    (h : data.names B=some (value,state,weight,id)) :
    input.partition.stateBlock state=B ∧theta P (input.packing.index.symm state)=(value : WithTop ℝ) ∧
    (∀v,input.partition.stateBlock v=B →theta P (input.packing.index.symm state)≤theta P (input.packing.index.symm v)) ∧
    B_0 P (input.packing.index.symm state)=(weight : WithTop ℝ) ∧P.isMacro id=true ∧G.w id=weight := by
  rw [data.names_eq] at h
  obtain ⟨hm,hb⟩:=(lookupArgminOrigin_found data.minima base.base B value state weight id).mp h
  rw [data.minima_eq] at hm
  have hmin:=buildStateArgminTable_minimizer input.partition.stateBlock data.threshold B value state hm
  have ho:=base.base_origin state weight id hb
  have hv:=base.base_eq state
  rw [hb] at hv
  have hθ : theta P (input.packing.index.symm state)=(value : WithTop ℝ) :=
    (data.threshold_eq state).symm.trans hmin.2.1
  refine ⟨hmin.1,hθ,?_,hv.symm,ho.1,ho.2⟩
  intro v hblock
  rw [←data.threshold_eq state,←data.threshold_eq v]
  exact hmin.2.2 v hblock

theorem present_iff_minimum (B : Fin input.partition.size) :
    (data.names B).isSome=(data.minima B).isSome := by
  rw [data.names_eq,lookupArgminOrigin_val]
  cases hm : data.minima B with
  | none =>rfl
  | some minimum =>
    rcases minimum with ⟨value,state⟩
    change ((base.base state).map (fun origin =>(value,state,origin.1,origin.2))).isSome=true
    cases hb : base.base state with
    | some origin =>rfl
    | none =>
      have hmin:=hm
      rw [data.minima_eq] at hmin
      have hor:=buildStateArgminTable_origin input.partition.stateBlock data.threshold B value state hmin
      have hθ : theta P (input.packing.index.symm state)=(value : WithTop ℝ) :=
        (data.threshold_eq state).symm.trans hor.2
      have hf : B_0 P (input.packing.index.symm state)<⊤ :=
        (B_0_lt_top_iff_theta_lt_top P _).mpr (by rw [hθ];exact WithTop.coe_lt_top _)
      have hv:=base.base_eq state
      rw [hb] at hv
      exact False.elim ((ne_of_lt hf) hv.symm)

end RuntimeAttachmentWitnesses
end SSSP.Local
