import SSSP.Local.RuntimeTreeBlockGraph
import SSSP.Local.LocalBlockSweep

/-! Store actual MST-backed closures under the runtime block IDs. Reversing the
state arcs reuses the same undirected tree and its retained labels. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (arcs : List (RadialArcRecord P))

abbrev RuntimeTreeBlockStore := (B : Fin partition.size) →
  Option (EmbeddedTreeBlock (radialMacroFreeGraph P index arcs) (fun v => partition.stateBlock v=B))

noncomputable def populateRuntimeTreeBlocks
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B) :
    List (Fin partition.size) → RuntimeTreeBlockStore P index partition arcs →
    Comp (RuntimeTreeBlockStore P index partition arcs)
  | [], cache => Comp.pure cache
  | B::rest, cache =>
    Comp.bind (buildRuntimeTreeBlock P index partition arcs (inputs B)) fun block =>
    Comp.bind (Comp.emit .arrayWrite (Function.update cache B (some block))) fun next =>
      populateRuntimeTreeBlocks inputs rest next

theorem populateRuntimeTreeBlocks_present
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B)
    (todo : List (Fin partition.size)) (cache : RuntimeTreeBlockStore P index partition arcs)
    (B : Fin partition.size) (hB : B∈todo ∨ (cache B).isSome=true) :
    ((populateRuntimeTreeBlocks P index partition arcs inputs todo cache).val B).isSome=true := by
  induction todo generalizing cache with
  | nil =>
    rcases hB with hB | hB
    · cases hB
    · exact hB
  | cons C rest ih =>
    simp only [populateRuntimeTreeBlocks,Comp.bind_val',Comp.emit_val]
    apply ih
    by_cases he : B=C
    · right
      subst C
      simp only [Function.update_self,Option.isSome_some]
    · rcases hB with hB | hB
      · exact Or.inl ((List.mem_cons.mp hB).resolve_left he)
      · right
        rwa [Function.update_of_ne he]

theorem populateRuntimeTreeBlocks_cost
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B)
    (todo : List (Fin partition.size)) (cache : RuntimeTreeBlockStore P index partition arcs) :
    (populateRuntimeTreeBlocks P index partition arcs inputs todo cache).cost =
      (todo.map (fun B => (buildRuntimeTreeBlock P index partition arcs (inputs B)).cost)).sum + todo.length := by
  induction todo generalizing cache with
  | nil => rfl
  | cons C rest ih =>
    simp only [populateRuntimeTreeBlocks,Comp.bind_cost',Comp.emit_cost,ih,List.map_cons,
      List.sum_cons,List.length_cons]
    omega

noncomputable def buildRuntimeTreeBlockTable
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B) :
    Comp (∀B,EmbeddedTreeBlock (radialMacroFreeGraph P index arcs) (fun v => partition.stateBlock v=B)) :=
  let initial := Comp.emitN .arrayWrite partition.size (fun _ => none)
  let run := populateRuntimeTreeBlocks P index partition arcs inputs (List.finRange partition.size) initial.val
  { val := fun B => (run.val B).get (populateRuntimeTreeBlocks_present P index partition arcs inputs
      (List.finRange partition.size) initial.val B (Or.inl (List.mem_finRange B)))
    trace := initial.trace ++ run.trace }

theorem buildRuntimeTreeBlockTable_cost
    (inputs : ∀B,RuntimeTreeBlockInput P index partition arcs B) :
    (buildRuntimeTreeBlockTable P index partition arcs inputs).cost = 2*partition.size +
      ((List.finRange partition.size).map (fun B => (buildRuntimeTreeBlock P index partition arcs (inputs B)).cost)).sum := by
  unfold buildRuntimeTreeBlockTable
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change partition.size + (populateRuntimeTreeBlocks P index partition arcs inputs _ _).cost = _
  rw [populateRuntimeTreeBlocks_cost,List.length_finRange]
  simp only [Comp.cost]
  omega

noncomputable def reverseRuntimeTreeBlock
    (ha : ∀x y k,(x,y,k)∈arcs ↔ P.HasArc x y k) {B : Fin partition.size}
    (block : EmbeddedTreeBlock (radialMacroFreeGraph P index arcs) (fun v => partition.stateBlock v=B)) :
    EmbeddedTreeBlock (radialReverseMacroFreeGraph P index arcs) (fun v => partition.stateBlock v=B) where
  graph := block.graph
  tree := block.tree
  isMST := block.isMST
  root := block.root
  rooted := block.rooted
  embed := block.embed
  injective := block.injective
  range_iff := block.range_iff
  local_arc := by
    intro i j e he
    apply (radialReverseMacroFreeGraph_transpose P index arcs ha _ _ _).mpr
    exact block.local_arc j i e (block.graph.edgeStep_symm he)
  internal_arc := by
    intro u v w hu hv he
    obtain ⟨j,i,e,hj,hi,hstep,hw⟩ := block.internal_arc v u w hv hu
      ((radialReverseMacroFreeGraph_transpose P index arcs ha _ _ _).mp he)
    exact ⟨i,j,e,hi,hj,block.graph.edgeStep_symm hstep,hw⟩

end SSSP.Local
