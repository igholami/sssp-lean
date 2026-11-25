import SSSP.Local.OwnerLabelPropagation
import SSSP.Primitives.ParentOrder

/-! Executed component labeling from a supplied list of owner pivots. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

structure SeededParents (G : Digraph) (seeds : List (Fin G.k)) where
  parent : Fin G.k → Option (Fin G.k)
  roots : ∀ v, parent v = none → v ∈ seeds
  acyclic : ∃ rank : Fin G.k → ℕ, ∀ v p, parent v = some p →
    v ∈ G.adj p ∧ rank p < rank v

noncomputable def buildSeededParents (G : Digraph) (seeds : List (Fin G.k))
    (hcover : ∀ v, ∃ s ∈ seeds, G.Reachable s v) : Comp (SeededParents G seeds) :=
  let run := seededForest G seeds
  let spec := seededForest_spec G seeds
  {val := {
    parent := run.val.parent
    roots := fun v hp => spec.2.2.1 v (seededForest_allVisited G seeds hcover v) hp
    acyclic := spec.2.2.2.2.2.1
  }, trace := run.trace}

noncomputable def buildSeededOwnerLabels (G : Digraph) (seeds : List (Fin G.k))
    (hcover : ∀ v, ∃ s ∈ seeds, G.Reachable s v) : Comp (Fin G.k → Fin G.k) :=
  Comp.bind (buildSeededParents G seeds hcover) fun data =>
  Comp.bind (buildParentOrder data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)) fun order =>
  Comp.bind (Comp.emitN .arrayWrite G.k (fun v : Fin G.k => v)) fun initial =>
    ownerLabelLoop data.parent (fun _ => false) order.vertices initial

theorem buildSeededOwnerLabels_correct (G : Digraph) (seeds : List (Fin G.k))
    (hcover : ∀ v, ∃ s ∈ seeds, G.Reachable s v) (target : Fin G.k → Fin G.k)
    (hseed : ∀ s ∈ seeds, target s = s)
    (harc : ∀ p v, v ∈ G.adj p → target v = target p) :
    (buildSeededOwnerLabels G seeds hcover).val = target := by
  let data := (buildSeededParents G seeds hcover).val
  let order := (buildParentOrder data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)).val
  have hnd := order.perm.symm.nodup (List.nodup_finRange G.k)
  have hsort : order.vertices.Pairwise (fun a b => order.vertices.idxOf a < order.vertices.idxOf b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  change (ownerLabelLoop data.parent (fun _ => false) order.vertices (fun v => v)).val = target
  apply ownerLabelLoop_correct data.parent (fun _ => false) target
    (by simp) (fun v hp => hseed v (data.roots v hp))
    (fun v p _ hp => harc p v (data.acyclic.choose_spec v p hp).1)
    (fun v => order.vertices.idxOf v) order.before order.vertices (fun v => v) hsort
  intro v hv
  exact False.elim (hv (order.perm.mem_iff.mpr (List.mem_finRange v)))

theorem buildSeededOwnerLabels_cost (G : Digraph) (seeds : List (Fin G.k))
    (hcover : ∀ v, ∃ s ∈ seeds, G.Reachable s v) :
    (buildSeededOwnerLabels G seeds hcover).cost ≤
      34 * G.k + seeds.length + 5 * G.l + 1 := by
  let data := (buildSeededParents G seeds hcover).val
  let ordering := buildParentOrder data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)
  have hs := (seededForest_spec G seeds).2.2.2.2.2.2
  have ho := buildParentOrder_cost data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)
  change ordering.cost ≤ 21 * G.k + 1 at ho
  have hl := ownerLabelLoop_cost data.parent (fun _ => false) ordering.val.vertices (fun v => v)
  have hlen : ordering.val.vertices.length = G.k := by
    simpa only [List.length_finRange] using ordering.val.perm.length_eq
  unfold buildSeededOwnerLabels
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change (seededForest G seeds).cost + (ordering.cost + (G.k +
    (ownerLabelLoop data.parent (fun _ => false) ordering.val.vertices (fun v => v)).cost)) ≤ _
  rw [hlen] at hl
  omega

noncomputable def propagateSeededParents {G : Digraph} {seeds : List (Fin G.k)}
    (data : SeededParents G seeds) : Comp (Fin G.k → Fin G.k) :=
  Comp.bind (buildParentOrder data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)) fun order =>
  Comp.bind (Comp.emitN .arrayWrite G.k (fun v : Fin G.k => v)) fun initial =>
    ownerLabelLoop data.parent (fun _ => false) order.vertices initial

theorem propagateSeededParents_correct {G : Digraph} {seeds : List (Fin G.k)}
    (data : SeededParents G seeds) (target : Fin G.k → Fin G.k)
    (hseed : ∀ s ∈ seeds, target s = s)
    (harc : ∀ p v, v ∈ G.adj p → target v = target p) :
    (propagateSeededParents data).val = target := by
  let order := (buildParentOrder data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)).val
  have hnd := order.perm.symm.nodup (List.nodup_finRange G.k)
  have hsort : order.vertices.Pairwise (fun a b => order.vertices.idxOf a < order.vertices.idxOf b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  change (ownerLabelLoop data.parent (fun _ => false) order.vertices (fun v => v)).val = target
  apply ownerLabelLoop_correct data.parent (fun _ => false) target
    (by simp) (fun v hp => hseed v (data.roots v hp))
    (fun v p _ hp => harc p v (data.acyclic.choose_spec v p hp).1)
    (fun v => order.vertices.idxOf v) order.before order.vertices (fun v => v) hsort
  intro v hv
  exact False.elim (hv (order.perm.mem_iff.mpr (List.mem_finRange v)))

theorem propagateSeededParents_cost {G : Digraph} {seeds : List (Fin G.k)}
    (data : SeededParents G seeds) : (propagateSeededParents data).cost ≤ 26 * G.k + 1 := by
  let ordering := buildParentOrder data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)
  have ho := buildParentOrder_cost data.parent data.acyclic.choose
    (fun v p hp => (data.acyclic.choose_spec v p hp).2)
  change ordering.cost ≤ 21 * G.k + 1 at ho
  have hl := ownerLabelLoop_cost data.parent (fun _ => false) ordering.val.vertices (fun v => v)
  have hlen : ordering.val.vertices.length = G.k := by
    simpa only [List.length_finRange] using ordering.val.perm.length_eq
  unfold propagateSeededParents
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change ordering.cost + (G.k +
    (ownerLabelLoop data.parent (fun _ => false) ordering.val.vertices (fun v => v)).cost) ≤ _
  rw [hlen] at hl
  omega

end SSSP.Local
