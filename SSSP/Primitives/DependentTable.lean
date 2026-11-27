import SSSP.Model.CostModel
import Mathlib.Data.Fintype.Basic

/-! Materialize a finite dependent family in an initialized optional cache. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev DependentTableStore {b : ℕ} (β : Fin b → Type) := (B : Fin b) → Option (β B)

noncomputable def populateDependentTable
    {b : ℕ} {β : Fin b → Type} (build : (B : Fin b) → Comp (β B)) :
    List (Fin b) → DependentTableStore β →
    Comp (DependentTableStore β)
  | [], cache => Comp.pure cache
  | B::rest, cache =>
    Comp.bind (build B) fun block =>
    Comp.bind (Comp.emit .arrayWrite (Function.update cache B (some block))) fun next =>
      populateDependentTable build rest next

theorem populateDependentTable_present
    {b : ℕ} {β : Fin b → Type} (build : (B : Fin b) → Comp (β B))
    (todo : List (Fin b)) (cache : DependentTableStore β)
    (B : Fin b) (hB : B∈todo ∨ (cache B).isSome=true) :
    ((populateDependentTable build todo cache).val B).isSome=true := by
  induction todo generalizing cache with
  | nil =>
    rcases hB with hB | hB
    · cases hB
    · exact hB
  | cons C rest ih =>
    simp only [populateDependentTable,Comp.bind_val',Comp.emit_val]
    apply ih
    by_cases he : B=C
    · right
      subst C
      simp only [Function.update_self,Option.isSome_some]
    · rcases hB with hB | hB
      · exact Or.inl ((List.mem_cons.mp hB).resolve_left he)
      · right
        rwa [Function.update_of_ne he]

theorem populateDependentTable_cost
    {b : ℕ} {β : Fin b → Type} (build : (B : Fin b) → Comp (β B))
    (todo : List (Fin b)) (cache : DependentTableStore β) :
    (populateDependentTable build todo cache).cost =
      (todo.map (fun B => (build B).cost)).sum + todo.length := by
  induction todo generalizing cache with
  | nil => rfl
  | cons C rest ih =>
    simp only [populateDependentTable,Comp.bind_cost',Comp.emit_cost,ih,List.map_cons,
      List.sum_cons,List.length_cons]
    omega

noncomputable def buildDependentTable
    {b : ℕ} {β : Fin b → Type} (build : (B : Fin b) → Comp (β B)) :
    Comp (∀B,β B) :=
  let initial := Comp.emitN .arrayWrite b (fun _ => none)
  let run := populateDependentTable build (List.finRange b) initial.val
  { val := fun B => (run.val B).get (populateDependentTable_present build
      (List.finRange b) initial.val B (Or.inl (List.mem_finRange B)))
    trace := initial.trace ++ run.trace }

theorem buildDependentTable_cost
    {b : ℕ} {β : Fin b → Type} (build : (B : Fin b) → Comp (β B)) :
    (buildDependentTable build).cost = 2*b +
      ((List.finRange b).map (fun B => (build B).cost)).sum := by
  unfold buildDependentTable
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change b + (populateDependentTable build _ _).cost = _
  rw [populateDependentTable_cost,List.length_finRange]
  simp only [Comp.cost]
  omega

end SSSP.Primitives
