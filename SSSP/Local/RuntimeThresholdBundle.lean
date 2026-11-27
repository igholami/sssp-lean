import SSSP.Local.RuntimePropagationTables
import SSSP.Local.RuntimeSelectedTreeBlockConstruction

/-! Retain the same selected MST edge arrays used by the threshold sweeps, so
join-event construction can consume them without rerunning MST selection. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (physical : Fin n → Fin G.n) (hphysical : ∀i,physical i=P.statePhys (index.symm i))
  (arcs : List (RadialArcRecord P)) (ha : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k)

noncomputable def computeRuntimeThresholdBundle
    (prepareTrees : Comp (∀B,RuntimeTreeBlockInput P index partition arcs B)) :
    Comp ((∀B,RuntimeSelectedTreeBlock P index partition arcs B) × LocalPropagationTables P) :=
  let trees := buildRuntimeSelectedTreeBlockTable P index partition arcs prepareTrees.val
  let values := buildRuntimePropagationTables P index partition physical hphysical arcs ha
    (fun B=>(trees.val B).block)
    (fun B=>reverseRuntimeTreeBlock P index partition arcs ha (trees.val B).block)
  ⟨(trees.val,values.val),prepareTrees.trace++trees.trace++values.trace⟩

 theorem computeRuntimeThresholdBundle_cost
    (prepareTrees : Comp (∀B,RuntimeTreeBlockInput P index partition arcs B)) :
    (computeRuntimeThresholdBundle P index partition physical hphysical arcs ha prepareTrees).cost ≤
      prepareTrees.cost + (buildRuntimeSelectedTreeBlockTable P index partition arcs prepareTrees.val).cost +
      (270*n+42*partition.size+130*arcs.length+2*G.n+112*G.m+10) := by
  have h := buildRuntimePropagationTables_cost P index partition physical hphysical arcs ha
    (fun B=>((buildRuntimeSelectedTreeBlockTable P index partition arcs prepareTrees.val).val B).block)
    (fun B=>reverseRuntimeTreeBlock P index partition arcs ha
      ((buildRuntimeSelectedTreeBlockTable P index partition arcs prepareTrees.val).val B).block)
  simp only [computeRuntimeThresholdBundle,Comp.cost,List.length_append]
  change prepareTrees.cost + (buildRuntimeSelectedTreeBlockTable P index partition arcs prepareTrees.val).cost +
    (buildRuntimePropagationTables P index partition physical hphysical arcs ha _ _).cost ≤ _
  simp only [Comp.cost] at h ⊢
  omega

end SSSP.Local
