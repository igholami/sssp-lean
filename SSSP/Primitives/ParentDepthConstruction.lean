import SSSP.Primitives.ParentOrder
import SSSP.Local.OwnerDecomposition

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Local
open scoped Classical

noncomputable def parentDepthStep {n : ℕ} (parent : Fin n → Option (Fin n))
    (v : Fin n) (depth : Fin n → ℕ) : Comp (Fin n → ℕ) :=
  Comp.bind (Comp.emit .arrayRead (parent v)) fun previous =>
    Comp.bind (Comp.emit .branch previous) fun previous =>
      match previous with
      | none => Comp.emit .arrayWrite (Function.update depth v 0)
      | some p => Comp.bind (Comp.emit .arrayRead (depth p)) fun old =>
          Comp.bind (Comp.emit .wordAdd (old + 1)) fun next =>
            Comp.emit .arrayWrite (Function.update depth v next)

@[simp] theorem parentDepthStep_val {n : ℕ} (parent : Fin n → Option (Fin n))
    (v z : Fin n) (depth : Fin n → ℕ) :
    (parentDepthStep parent v depth).val z = if z = v then
      match parent v with | none => 0 | some p => depth p + 1
      else depth z := by
  cases hp : parent v <;> simp [parentDepthStep,Comp.bind_val',Comp.emit_val,hp,Function.update_apply]

theorem parentDepthStep_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (v : Fin n) (depth : Fin n → ℕ) : (parentDepthStep parent v depth).cost ≤ 5 := by
  cases hp : parent v <;> simp [parentDepthStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hp]

noncomputable def parentDepthLoop {n : ℕ} (parent : Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → ℕ) → Comp (Fin n → ℕ)
  | [], depth => Comp.pure depth
  | v :: vs, depth => Comp.bind (parentDepthStep parent v depth) fun next => parentDepthLoop parent vs next

theorem parentDepthLoop_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (vs : List (Fin n)) (depth : Fin n → ℕ) :
    (parentDepthLoop parent vs depth).cost ≤ 5 * vs.length := by
  induction vs generalizing depth with
  | nil => simp [parentDepthLoop]
  | cons v vs ih =>
    have h := parentDepthStep_cost parent v depth
    have ht := ih (parentDepthStep parent v depth).val
    simp only [parentDepthLoop,Comp.bind_cost',List.length_cons]
    omega

theorem parentDepthLoop_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (target : Fin n → ℕ)
    (hrec : ∀ v, target v = match parent v with | none => 0 | some p => target p + 1)
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (vs : List (Fin n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
    (depth : Fin n → ℕ) (hi : ∀ v, v ∉ vs → depth v = target v) :
    (parentDepthLoop parent vs depth).val = target := by
  induction vs generalizing depth with
  | nil => funext v; exact hi v (by simp)
  | cons v vs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    have hparent : ∀ p, parent v = some p → depth p = target p := by
      intro p hp
      apply hi
      intro hh
      have hl := hrank v p hp
      rcases List.mem_cons.mp hh with rfl | hh
      · omega
      · have := hhead p hh; omega
    have hv : (parentDepthStep parent v depth).val v = target v := by
      rw [parentDepthStep_val,if_pos rfl,hrec]
      cases hp : parent v with
      | none => rfl
      | some p => simp only [hparent p hp]
    simp only [parentDepthLoop,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases hzv : z = v
    · subst z; exact hv
    · rw [parentDepthStep_val,if_neg hzv]
      exact hi z (by simp [hzv,hz])

noncomputable def buildParentDepths {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    Comp (Fin n → ℕ) :=
  Comp.bind (buildParentOrder parent rank hrank) fun order =>
    Comp.bind (Comp.emitN .arrayWrite n (fun _ => 0)) fun initial =>
      parentDepthLoop parent order.vertices initial

theorem buildParentDepths_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (target : Fin n → ℕ)
    (hrec : ∀ v, target v = match parent v with | none => 0 | some p => target p + 1) :
    (buildParentDepths parent rank hrank).val = target := by
  let order := (buildParentOrder parent rank hrank).val
  have hnd := order.perm.symm.nodup (List.nodup_finRange n)
  have hsort : order.vertices.Pairwise fun u v => order.vertices.idxOf u < order.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  change (parentDepthLoop parent order.vertices (fun _ => 0)).val = target
  apply parentDepthLoop_correct parent target hrec (fun v => order.vertices.idxOf v)
    order.before order.vertices hsort
  intro v hv
  exact False.elim (hv (order.perm.mem_iff.mpr (List.mem_finRange v)))

theorem buildParentDepths_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v) :
    (buildParentDepths parent rank hrank).cost ≤ 27 * n + 1 := by
  let order := buildParentOrder parent rank hrank
  have ho := buildParentOrder_cost parent rank hrank
  have hl := parentDepthLoop_cost parent order.val.vertices (fun _ => 0)
  have hlen : order.val.vertices.length = n := by
    simpa only [List.length_finRange] using order.val.perm.length_eq
  rw [hlen] at hl
  change order.cost ≤ _ at ho
  unfold buildParentDepths
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change order.cost + (n + (parentDepthLoop parent order.val.vertices (fun _ => 0)).cost) ≤ _
  omega

noncomputable def cacheRootedTreeDepths {n : ℕ} (F : RootedTree n) :
    Comp {prepared : RootedTree n // prepared = F} := by
  let hrank : ∀ v p, F.parent v = some p → F.depth p < F.depth v :=
    fun v p hp => by have := F.depth_parent v p hp; omega
  let run := buildParentDepths F.parent F.depth hrank
  have heq : run.val = F.depth := by
    apply buildParentDepths_correct
    intro v
    cases hp : F.parent v with
    | none => exact F.depth_root v hp
    | some p => exact F.depth_parent v p hp
  let prepared : RootedTree n := {
    parent := F.parent
    depth := run.val
    depth_root := by rw [heq]; exact F.depth_root
    depth_parent := by rw [heq]; exact F.depth_parent }
  have hprepared : prepared = F := by
    cases F
    simp only [prepared,RootedTree.mk.injEq,true_and]
    exact heq
  exact { val := ⟨prepared,hprepared⟩
          trace := run.trace }

theorem cacheRootedTreeDepths_cost {n : ℕ} (F : RootedTree n) :
    (cacheRootedTreeDepths F).cost ≤ 27 * n + 1 :=
  buildParentDepths_cost F.parent F.depth _

end SSSP.Primitives
