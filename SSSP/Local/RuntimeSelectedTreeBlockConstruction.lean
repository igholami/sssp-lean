import SSSP.Local.RuntimeTreeBlockGraph

/-! Retain the actual selected edge lists alongside each computed block tree. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (RadialArcRecord P))

abbrev RuntimeSelectedTreeBlockStore := (B : Fin partition.size) →
  Option (RuntimeSelectedTreeBlock P index partition arcs B)

noncomputable def populateRuntimeSelectedTreeBlocks
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B) :
    List (Fin partition.size) → RuntimeSelectedTreeBlockStore P index partition arcs →
    Comp (RuntimeSelectedTreeBlockStore P index partition arcs)
  | [], cache => Comp.pure cache
  | B::rest, cache =>
    Comp.bind (buildRuntimeSelectedTreeBlock P index partition arcs (inputs B)) fun block =>
    Comp.bind (Comp.emit .arrayWrite (Function.update cache B (some block))) fun next =>
      populateRuntimeSelectedTreeBlocks inputs rest next

theorem populateRuntimeSelectedTreeBlocks_present
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B)
    (todo : List (Fin partition.size)) (cache : RuntimeSelectedTreeBlockStore P index partition arcs)
    (B : Fin partition.size) (hB : B∈todo ∨ (cache B).isSome=true) :
    ((populateRuntimeSelectedTreeBlocks P index partition arcs inputs todo cache).val B).isSome=true := by
  induction todo generalizing cache with
  | nil =>
    rcases hB with hB | hB
    · cases hB
    · exact hB
  | cons C rest ih =>
    simp only [populateRuntimeSelectedTreeBlocks,Comp.bind_val',Comp.emit_val]
    apply ih
    by_cases he : B=C
    · right
      subst C
      simp only [Function.update_self,Option.isSome_some]
    · rcases hB with hB | hB
      · exact Or.inl ((List.mem_cons.mp hB).resolve_left he)
      · right
        rwa [Function.update_of_ne he]

theorem populateRuntimeSelectedTreeBlocks_cost
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B)
    (todo : List (Fin partition.size)) (cache : RuntimeSelectedTreeBlockStore P index partition arcs) :
    (populateRuntimeSelectedTreeBlocks P index partition arcs inputs todo cache).cost =
      (todo.map (fun B => (buildRuntimeSelectedTreeBlock P index partition arcs (inputs B)).cost)).sum + todo.length := by
  induction todo generalizing cache with
  | nil => rfl
  | cons C rest ih =>
    simp only [populateRuntimeSelectedTreeBlocks,Comp.bind_cost',Comp.emit_cost,ih,List.map_cons,
      List.sum_cons,List.length_cons]
    omega

noncomputable def buildRuntimeSelectedTreeBlockTable
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B) :
    Comp (∀B,RuntimeSelectedTreeBlock P index partition arcs B) :=
  let initial := Comp.emitN .arrayWrite partition.size (fun _ => none)
  let run := populateRuntimeSelectedTreeBlocks P index partition arcs inputs (List.finRange partition.size) initial.val
  { val := fun B => (run.val B).get (populateRuntimeSelectedTreeBlocks_present P index partition arcs inputs
      (List.finRange partition.size) initial.val B (Or.inl (List.mem_finRange B)))
    trace := initial.trace ++ run.trace }

theorem buildRuntimeSelectedTreeBlockTable_cost
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B) :
    (buildRuntimeSelectedTreeBlockTable P index partition arcs inputs).cost = 2*partition.size +
      ((List.finRange partition.size).map (fun B => (buildRuntimeSelectedTreeBlock P index partition arcs (inputs B)).cost)).sum := by
  unfold buildRuntimeSelectedTreeBlockTable
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change partition.size + (populateRuntimeSelectedTreeBlocks P index partition arcs inputs _ _).cost = _
  rw [populateRuntimeSelectedTreeBlocks_cost,List.length_finRange]
  simp only [Comp.cost]
  omega

end SSSP.Local
