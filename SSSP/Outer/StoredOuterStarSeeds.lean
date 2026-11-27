import SSSP.Outer.StoredOuterBaseValues
import SSSP.Outer.StoredOuterRadialGraph
import SSSP.Primitives.DependentTableValues

/-! Star seed arrays use retained native-entry and physical-projection caches.
The ordinary/special test uses numeric segment addresses. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (radial : StoredOuterRadialGraph data) (input : StoredOuterSeedInput D cert hmst)

noncomputable def buildStoredIncomingStarSeeds : Comp (Fin data.size → WithTop ℝ) :=
  buildMacroSeeds input.macroFlag input.source input.target radial.nativeEntry input.weight

noncomputable def buildStoredPhysicalStarMin : Comp (Fin G.n → WithTop ℝ) :=
  buildMacroSeeds input.macroFlag input.source input.target (fun v => v) input.weight

noncomputable def readStoredOutgoingStarSeed (physical : Fin G.n → WithTop ℝ) (v : Fin data.size) :
    Comp (WithTop ℝ) :=
  Comp.bind (Comp.emit .wordCmp (decide (v.val<ordinary.arrays.inverse.size))) fun flag =>
  Comp.bind (Comp.emit .branch flag) fun isOrdinary =>
    if isOrdinary then
      Comp.bind (Comp.emit .arrayRead (radial.state.physical v)) fun source =>
      Comp.bind (Comp.emit .arrayRead (physical source)) fun value => Comp.emit .arrayWrite value
    else Comp.bind (Comp.emit .realInf (⊤ : WithTop ℝ)) fun value => Comp.emit .arrayWrite value

@[simp] theorem readStoredOutgoingStarSeed_val (physical : Fin G.n → WithTop ℝ) (v : Fin data.size) :
    (readStoredOutgoingStarSeed radial physical v).val=
      if v.val<ordinary.arrays.inverse.size then physical (radial.state.physical v) else ⊤ := by
  unfold readStoredOutgoingStarSeed
  simp only [Comp.bind_val',Comp.emit_val,decide_eq_true_eq]
  split <;> rfl

theorem readStoredOutgoingStarSeed_cost (physical : Fin G.n → WithTop ℝ) (v : Fin data.size) :
    (readStoredOutgoingStarSeed radial physical v).cost ≤ 5 := by
  unfold readStoredOutgoingStarSeed
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  by_cases h : v.val<ordinary.arrays.inverse.size <;>
    simp only [h,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,
      Comp.bind_cost',Comp.emit_cost,Comp.emit_val] <;> decide

noncomputable def buildStoredOutgoingStarSeeds : Comp (Fin data.size → WithTop ℝ) :=
  Comp.bind (buildStoredPhysicalStarMin input) fun physical =>
    buildDependentTable (readStoredOutgoingStarSeed radial physical)

theorem buildStoredIncomingStarSeeds_cost :
    (buildStoredIncomingStarSeeds radial input).cost ≤ data.size+28*input.m+1 :=
  buildMacroSeeds_cost _ _ _ _ _

theorem buildStoredOutgoingStarSeeds_cost :
    (buildStoredOutgoingStarSeeds radial input).cost ≤ G.n+28*input.m+7*data.size+1 := by
  have hp := buildMacroSeeds_cost input.macroFlag input.source input.target (fun v => v) input.weight
  have hs : ∀vs : List (Fin data.size),
      (vs.map (fun v => (readStoredOutgoingStarSeed radial (buildStoredPhysicalStarMin input).val v).cost)).sum ≤
      5*vs.length := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      have hv := readStoredOutgoingStarSeed_cost radial (buildStoredPhysicalStarMin input).val v
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have h := hs (List.finRange data.size)
  simp only [List.length_finRange] at h
  rw [buildStoredOutgoingStarSeeds,Comp.bind_cost',buildDependentTable_cost]
  change (buildStoredPhysicalStarMin input).cost ≤ G.n+28*input.m+1 at hp
  omega
end SSSP.Outer
