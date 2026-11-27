import SSSP.Primitives.KruskalMergeInvariant
import SSSP.Primitives.KruskalMergeQueries

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def kruskalUnionOps {n k : ℕ} (events : List (KruskalMergeEvent n k)) : List (UFOp n) :=
  events.map fun e => .union e.src e.dst

/-- The extra component-root reads and compressed finds in the reconstruction
pass leave exactly the equivalence classes of the corresponding union sequence. -/
theorem kruskalMergeLoop_root_equiv {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (s : KruskalMergeState n k) (hs : UFInv s.components) (t : UFState n) (ht : UFInv t)
    (he : ∀ u v, rootOf s.components u = rootOf s.components v ↔ rootOf t u = rootOf t v) :
    ∀ u v, rootOf (kruskalMergeLoop events s).val.components u =
        rootOf (kruskalMergeLoop events s).val.components v ↔
      rootOf (ufRunFrom t (kruskalUnionOps events)).val.1 u =
        rootOf (ufRunFrom t (kruskalUnionOps events)).val.1 v := by
  induction events generalizing s t with
  | nil => exact he
  | cons e events ih =>
    have hs' := kruskalMergeStep_inv s hs e.src e.dst e.node e.weight
    obtain ⟨ht',hrel⟩ := ufUnion_spec ht e.src e.dst
    have he' : ∀ u v,
        rootOf (kruskalMergeStep s e.src e.dst e.node e.weight).val.components u =
          rootOf (kruskalMergeStep s e.src e.dst e.node e.weight).val.components v ↔
        rootOf (ufUnion t e.src e.dst).val u = rootOf (ufUnion t e.src e.dst).val v := by
      intro u v
      rw [kruskalMergeStep_components,
        (findMergeRepresentatives_components s.components hs e.src e.dst).2.2 u v,hrel u v]
      simp only [he]
    have hi := ih (kruskalMergeStep s e.src e.dst e.node e.weight).val hs'
      (ufUnion t e.src e.dst).val ht' he'
    simpa only [kruskalMergeLoop,kruskalUnionOps,List.map_cons,ufRunFrom,ufStep,
      Comp.bind_val',Comp.pure_val] using hi

theorem buildKruskalMerges_connected {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (u v : Fin n) :
    rootOf (buildKruskalMerges leaf events).val.components u =
        rootOf (buildKruskalMerges leaf events).val.components v ↔
      ufEquiv (kruskalUnionOps events) u v := by
  have hi := kruskalMergeLoop_root_equiv events (kruskalMergeInit leaf).val
    (ufInit_inv n) (ufInit n).val (ufInit_inv n) (fun _ _ => Iff.rfl) u v
  have hc := (ufRunOps_correct n (kruskalUnionOps events)).2 u v
  exact hi.trans hc

theorem buildKruskalMergeIndex_connected {n k : ℕ} (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) (u v : Fin n) :
    (buildKruskalMergeIndex leaf events horder hf).val.forest.sameComponent (leaf u) (leaf v) ↔
      ufEquiv (kruskalUnionOps events) u v := by
  have hi := buildKruskalMerges_componentInv leaf hinj events horder hf
  exact (hi.rooted_components _ (buildKruskalMergeIndex_parent leaf events horder hf) u v).trans
    (buildKruskalMerges_connected leaf events u v)

end SSSP.Primitives
