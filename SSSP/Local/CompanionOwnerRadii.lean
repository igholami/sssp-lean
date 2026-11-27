import SSSP.Primitives.TreeRootValueScaling
import SSSP.Local.OwnerConstructionData

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer

structure CompanionOwnerRadii (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (assignment : OwnerAssignmentData (scaledPosGraph G shift) T b) where
  rawR : Fin G.n → ℝ
  rawr : Fin G.n → ℝ
  upper_scaled : ∀ v, (2:ℝ)^shift * rawR v = (buildOwnerRadiusData assignment).val.R v
  lower_scaled : ∀ v, (2:ℝ)^shift * rawr v = (buildOwnerRadiusData assignment).val.r v

/-- Reuse the actual scaled run's parent and retained-edge arrays, but read
the corresponding original input edge weights. No original radius is
obtained by dividing a scaled register. -/
noncomputable def buildCompanionOwnerRadii (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (assignment : OwnerAssignmentData (scaledPosGraph G shift) T b) :
    Comp (CompanionOwnerRadii G shift assignment) := by
  let rank := assignment.acyclic.choose
  let hrank := assignment.acyclic.choose_spec
  let raw := computeOwnerRootValues G.toMultigraph assignment.parent assignment.retained rank hrank
  have hscale := computeOwnerRootValues_scale G.toMultigraph ((2:ℝ)^shift) (by positivity)
    assignment.parent assignment.retained rank hrank
  have hR : ∀ v, (2:ℝ)^shift * raw.val.1 v = (buildOwnerRadiusData assignment).val.R v := by
    intro v
    exact (congrArg (fun labels => labels.1 v) hscale).symm
  have hr : ∀ v, (2:ℝ)^shift * raw.val.2 v = (buildOwnerRadiusData assignment).val.r v := by
    intro v
    exact (congrArg (fun labels => labels.2 v) hscale).symm
  exact {val := ⟨raw.val.1,raw.val.2,hR,hr⟩,trace := raw.trace}

theorem buildCompanionOwnerRadii_cost (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (assignment : OwnerAssignmentData (scaledPosGraph G shift) T b) :
    (buildCompanionOwnerRadii G shift assignment).cost ≤ 46*G.n+2 := by
  have hcard : assignment.retained.toFinset.card ≤ T.edges.card := by
    rw [assignment.retained_spec]
    exact Finset.card_le_card Finset.sdiff_subset
  rw [List.toFinset_card_of_nodup assignment.retained_nodup] at hcard
  have ht := T.card_edges (scaledPosGraph G shift).n_pos
  change T.edges.card+1=G.n at ht
  have hlen : assignment.retained.length ≤ G.n := by omega
  exact computeOwnerRootValues_cost G.toMultigraph assignment.parent assignment.retained
    assignment.acyclic.choose assignment.acyclic.choose_spec hlen

structure OwnerCompanionRadii (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b) where
  rawR : Fin G.n → ℝ
  rawr : Fin G.n → ℝ
  upper_scaled : ∀ v, (2:ℝ)^shift * rawR v = data.decomp.R v
  lower_scaled : ∀ v, (2:ℝ)^shift * rawr v = data.decomp.r v

noncomputable def buildOwnerCompanionRadii (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b) :
    Comp (OwnerCompanionRadii G shift data) :=
  let run := buildCompanionOwnerRadii G shift data.assignment
  {val := ⟨run.val.rawR,run.val.rawr,
      fun v => (run.val.upper_scaled v).trans (data.radii_eq v).1.symm,
      fun v => (run.val.lower_scaled v).trans (data.radii_eq v).2.symm⟩,
   trace := run.trace}

theorem buildOwnerCompanionRadii_cost (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b) :
    (buildOwnerCompanionRadii G shift data).cost ≤ 46*G.n+2 :=
  buildCompanionOwnerRadii_cost G shift data.assignment

end SSSP.Local
