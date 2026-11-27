import SSSP.Primitives.EulerTourConstruction
import SSSP.Primitives.ParentOrder

/-! Shared correctness kernel for stored vertex-array passes in dependency order. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def runVertexPass {n : ℕ} {α : Type} (step : Fin n → (Fin n → α) → Comp (Fin n → α)) :
    List (Fin n) → (Fin n → α) → Comp (Fin n → α)
  | [],table => Comp.pure table
  | v::rest,table => Comp.bind (step v table) (runVertexPass step rest)

theorem runVertexPass_correct {n : ℕ} {α : Type}
    (step : Fin n → (Fin n → α) → Comp (Fin n → α))
    (dependency : Fin n → Fin n → Prop) (target : Fin n → α)
    (hcomputed : ∀ v table,(∀ d,dependency d v → table d=target d) → (step v table).val v=target v)
    (hother : ∀ v table z,z≠v → (step v table).val z=table z)
    (rank : Fin n → ℕ) (hr : ∀ d v,dependency d v → rank d<rank v)
    (vertices : List (Fin n)) (hs : vertices.Pairwise (fun u v => rank u<rank v))
    (table : Fin n → α) (hi : ∀ v,v∉vertices → table v=target v) :
    (runVertexPass step vertices table).val=target := by
  induction vertices generalizing table with
  | nil => funext v;exact hi v (by simp)
  | cons v rest ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    have hv : (step v table).val v=target v := by
      apply hcomputed
      intro d hd
      apply hi
      have hlt := hr d v hd
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have hh:=hhead d hm;omega
    simp only [runVertexPass,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases he : z=v
    · subst z;exact hv
    · rw [hother v table z he]
      exact hi z (by simp [he,hz])

theorem runVertexPass_cost {n : ℕ} {α : Type}
    (step : Fin n → (Fin n → α) → Comp (Fin n → α)) (bound : Fin n → ℕ)
    (hcost : ∀ v table,(step v table).cost ≤ bound v)
    (vertices : List (Fin n)) (table : Fin n → α) :
    (runVertexPass step vertices table).cost ≤ (vertices.map bound).sum := by
  induction vertices generalizing table with
  | nil => rfl
  | cons v rest ih =>
    have hs := hcost v table
    have hr := ih (step v table).val
    simp only [runVertexPass,Comp.bind_cost',List.map_cons,List.sum_cons]
    omega

/-- A parent-first order comes from the constructed parent adjacency scan. -/
noncomputable def buildTreeParentOrder {n : ℕ} (F : RootedForest n) : Comp (ParentOrder F.parent) :=
  buildParentOrder F.parent F.depth (fun v p hp => by have h:=F.depth_parent v p hp;omega)

@[simp] theorem buildTreeParentOrder_cost {n : ℕ} (F : RootedForest n) :
    (buildTreeParentOrder F).cost ≤ 21*n+1 := buildParentOrder_cost _ _ _

theorem parentOrder_length {n : ℕ} {parent : Fin n → Option (Fin n)} (order : ParentOrder parent) :
    order.vertices.length=n := by
  have hh := order.perm.length_eq
  simpa only [List.length_finRange] using hh

theorem parentOrder_sorted {n : ℕ} {parent : Fin n → Option (Fin n)} (order : ParentOrder parent) :
    order.vertices.Pairwise (fun u v => order.vertices.idxOf u<order.vertices.idxOf v) := by
  have hn := order.perm.symm.nodup (List.nodup_finRange n)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa only [hn.idxOf_getElem i hi,hn.idxOf_getElem j hj] using hij

theorem parentOrder_idx_bound {n : ℕ} {parent : Fin n → Option (Fin n)}
    (order : ParentOrder parent) (v : Fin n) : order.vertices.idxOf v<n := by
  have hh := List.idxOf_lt_length_iff.mpr (order.perm.mem_iff.mpr (List.mem_finRange v))
  have hl := parentOrder_length order
  omega

theorem childOrder_sorted {n : ℕ} {parent : Fin n → Option (Fin n)} (order : ParentOrder parent) :
    order.vertices.reverse.Pairwise (fun u v => n-order.vertices.idxOf u<n-order.vertices.idxOf v) := by
  rw [List.pairwise_reverse]
  have hn := order.perm.symm.nodup (List.nodup_finRange n)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [hn.idxOf_getElem i hi,hn.idxOf_getElem j hj]
  have hl := parentOrder_length order
  omega

theorem sumVertexWeights_eq_finite_sum {α : Type} [DecidableEq α]
    (items : List α) (hnd : items.Nodup) (f : α → ℕ) :
    (items.map f).sum = ∑ x ∈ items.toFinset,f x := by
  induction items with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨hn,hr⟩ := List.nodup_cons.mp hnd
    have hn' : x∉rest.toFinset := by simpa using hn
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert hn',ih hr]

theorem treeChildLengthSum_le {n : ℕ} (F : RootedForest n) (input : OrderedTreeInput F) :
    (∑ v : Fin n,(input.childArray v).length)≤n := by
  simp_rw [input.childArray_eq,← (buildOrderedTreeInput F).val.childArray_eq]
  change (∑ v : Fin n,((SSSP.External.buildStaticTreeInput F).val.children v).length)≤n
  exact (SSSP.External.buildStaticTreeInput F).val.children_size

theorem parentOrder_childLengthSum_le {n : ℕ} (F : RootedForest n)
    (input : OrderedTreeInput F) (order : ParentOrder F.parent) :
    (order.vertices.map (fun v => (input.childArray v).length)).sum≤n := by
  rw [sumVertexWeights_eq_finite_sum _ (order.perm.symm.nodup (List.nodup_finRange n))]
  have hall : order.vertices.toFinset=Finset.univ := by
    ext v
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact order.perm.mem_iff.mpr (List.mem_finRange v)
  rw [hall]
  exact treeChildLengthSum_le F input

end SSSP.Primitives
