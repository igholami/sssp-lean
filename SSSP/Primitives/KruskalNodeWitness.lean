import SSSP.Primitives.KruskalMergeValues
import SSSP.Primitives.KruskalMergePrefixes
import SSSP.Primitives.TreeForest

/-! Every nonzero merge height belongs to an actual pair LCA. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

theorem buildKruskalMerges_nonzero_event_lca_witness {n k : ℕ} (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) (events : List (KruskalMergeEvent n k)) :
    ∀ (horder : events.Pairwise fun a b => a.node.val<b.node.val)
      (hf : ∀e∈events,∀r,(leaf r).val<e.node.val)
      (F : RootedForest k) (hF : F.parent=(buildKruskalMerges leaf events).val.parent)
      (w : Fin k), (buildKruskalMerges leaf events).val.height w≠0 →
      ∃e∈events,e.node=w ∧ e.weight=(buildKruskalMerges leaf events).val.height w ∧ e.src≠e.dst ∧ F.lca (leaf e.src) (leaf e.dst)=some w := by
  induction events using List.reverseRecOn with
  | nil => intro horder hf F hF w hw;exact False.elim (hw rfl)
  | append_singleton front e ih =>
    intro horder hf F hF w hw
    obtain ⟨hord,_,hcross⟩ := List.pairwise_append.mp horder
    have hfl : ∀f∈front,∀r,(leaf r).val<f.node.val :=
      fun f hm => hf f (List.mem_append_left _ hm)
    let s := (buildKruskalMerges leaf front).val
    have hp : MergeParentsIncreasing s := buildKruskalMerges_parents leaf front hord hfl
    have hi := buildKruskalMerges_componentInv leaf hinj front hord hfl
    have hb : KruskalAllocatedBelow s e.node.val :=
      buildKruskalMerges_allocated leaf front e.node.val
        (hf e (List.mem_append_right _ (List.mem_singleton_self e)))
        (fun f hm => hcross f hm e (List.mem_singleton_self e))
    let rank : Fin k→ℕ := fun z => k-z.val
    have hrank : ∀z p,s.parent z=some p → rank p<rank z := by
      intro z p hh
      have hh' := hp z p hh
      dsimp only [rank]
      omega
    let old := (buildRankedForest s.parent rank hrank).val
    have hold : old.parent=s.parent := rfl
    have hstep := buildKruskalMerges_append_one leaf front e
    have hnew : F.parent=(kruskalMergeStep s e.src e.dst e.node e.weight).val.parent :=
      hF.trans (congrArg KruskalMergeState.parent hstep)
    by_cases heq : rootOf s.components e.src=rootOf s.components e.dst
    · have he := findMergeRepresentatives_same s.components hi.valid e.src e.dst heq
      have hrep := findMergeRepresentatives_components s.components hi.valid e.src e.dst
      have hlr : (findMergeRepresentatives s.components e.src e.dst).val.left=
          (findMergeRepresentatives s.components e.src e.dst).val.right := hrep.1.trans (heq.trans hrep.2.1.symm)
      have hsheight : (buildKruskalMerges leaf (front++[e])).val.height=s.height := by
        rw [hstep]
        change (kruskalMergeStep s e.src e.dst e.node e.weight).val.height=s.height
        rw [kruskalMergeStep_val]
        simp only [hlr,↓reduceIte]
      have hparent : F.parent=old.parent := by
        rw [hnew,kruskalMergeStep_val]
        simp only [hlr,↓reduceIte]
        exact hold.symm
      rw [hsheight] at hw
      obtain ⟨f,hf,hn,hwf,hne,huv⟩ := ih hord hfl old hold w hw
      exact ⟨f,List.mem_append_left _ hf,hn,hwf.trans (congrFun hsheight w).symm,hne,(old.lca_of_parent_eq F hparent _ _).trans huv⟩
    · by_cases hwe : w=e.node
      · subst w
        have hc := kruskalMergeStep_cross_value s hi hp e.src e.dst e.node e.weight hb
          old F hold hnew e.src e.dst rfl rfl heq
        exact ⟨e,List.mem_append_right _ (List.mem_singleton_self e),rfl,
          (by rw [hstep]; exact hc.2.symm),(fun h => heq (congrArg (rootOf s.components) h)),hc.1⟩
      · have hsheight : (buildKruskalMerges leaf (front++[e])).val.height w=s.height w := by
          rw [hstep,kruskalMergeStep_val]
          dsimp only
          split_ifs
          · rfl
          · exact Function.update_of_ne hwe _ _
        rw [hsheight] at hw
        obtain ⟨f,hf,hn,hwf,hne,huv⟩ := ih hord hfl old hold w hw
        exact ⟨f,List.mem_append_left _ hf,hn,hwf.trans hsheight.symm,hne,(kruskalMergeStep_preserves_value s hi hp e.src e.dst e.node e.weight hb
          old F hold hnew f.src f.dst w huv).1⟩

theorem buildKruskalMerges_nonzero_lca_witness {n k : ℕ} (leaf : Fin n → Fin k)
    (hinj : Function.Injective leaf) (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val<b.node.val)
    (hf : ∀e∈events,∀r,(leaf r).val<e.node.val)
    (F : RootedForest k) (hF : F.parent=(buildKruskalMerges leaf events).val.parent)
    (w : Fin k) (hw : (buildKruskalMerges leaf events).val.height w≠0) :
    ∃u v,u≠v ∧ F.lca (leaf u) (leaf v)=some w := by
  obtain ⟨e,he,hn,hwf,hne,hl⟩ := buildKruskalMerges_nonzero_event_lca_witness leaf hinj events horder hf F hF w hw
  exact ⟨e.src,e.dst,hne,hl⟩

end SSSP.Primitives
