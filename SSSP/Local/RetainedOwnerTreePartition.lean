import SSSP.Local.OwnerRetainedEdges
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical
noncomputable def buildRetainedOwnerTreePartition {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (rooted : RootedEdgeTree T root) (cuts : List (Fin G.m))
    (hcuts : ∀ e ∈ cuts, e ∈ T.edges)
    (selected : List (Fin G.m)) (nodup : selected.Nodup) (hselected : selected.toFinset=T.edges) : Comp (OwnerTreePartition T cuts) := by
  have hmem : ∀e,e∈selected ↔e∈T.edges := by intro e;rw [←hselected,List.mem_toFinset]
  let flagRun := buildCutChildFlags G rooted.forest.parent cuts
  let flags : {f : Fin G.n → Bool // ∀ v, f v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G rooted.forest.parent e = some v} :=
    ⟨flagRun.val,buildCutChildFlags_val G rooted.forest.parent cuts⟩
  exact Comp.bind (⟨flags,flagRun.trace⟩ : Comp {f : Fin G.n → Bool // ∀ v, f v = true ↔
      ∃ e ∈ cuts, orientedTreeTarget G rooted.forest.parent e = some v}) fun bits => by
    rcases bits with ⟨raw,rawspec⟩
    let run := partitionSelectedEdges G rooted.forest.parent raw selected
    have hp : rooted.forest.parent = treeParent T root := congrArg RootedTree.parent rooted.forest_eq
    have hbits : ∀ v, raw v = true ↔
        ∃ e ∈ cuts, orientedTreeTarget G (treeParent T root) e = some v := by
      simpa only [hp] using rawspec
    have hval := partitionSelectedEdges_val G rooted.forest.parent raw selected
    have hkeep : run.val.1 = selected.filter (fun e => decide (e ∉ cuts)) := by
      rw [show run.val.1 = _ from congrArg Prod.fst hval]
      simp only [hp]
      apply List.filter_congr
      intro e he
      exact retainedEdge_test T root cuts hcuts raw hbits ((hmem e).mp he)
    have hcut : run.val.2 = selected.filter (fun e => decide (e ∈ cuts)) := by
      rw [show run.val.2 = _ from congrArg Prod.snd hval]
      simp only [hp]
      apply List.filter_congr
      intro e he
      have heT := (hmem e).mp he
      obtain ⟨v,hv⟩ := orientedTarget_total T root heT
      have ht := retainedEdge_test T root cuts hcuts raw hbits heT
      rw [hv] at ht ⊢
      by_cases hm : e ∈ cuts <;> cases hf : raw v <;> simp_all
    exact ⟨{
      retained := run.val.1
      retained_nodup := by rw [hkeep]; exact nodup.filter _
      retained_spec := by rw [hkeep]; ext e; simp [hmem]
      cutList := run.val.2
      cutList_nodup := by rw [hcut]; exact nodup.filter _
      cutList_spec := by
        rw [hcut]
        ext e
        simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
        exact ⟨fun h => h.2,fun h => ⟨(hmem e).mpr (hcuts e h),h⟩⟩
    },run.trace⟩

theorem buildRetainedOwnerTreePartition_cost {G : Multigraph} (T : SpanningTree G)
    (root : Fin G.n) (rooted : RootedEdgeTree T root) (cuts : List (Fin G.m))
    (hcuts : ∀ e ∈ cuts, e ∈ T.edges)
    (selected : List (Fin G.m)) (nodup : selected.Nodup) (hselected : selected.toFinset=T.edges) :
    (buildRetainedOwnerTreePartition T root rooted cuts hcuts selected nodup hselected).cost ≤ 11 * G.n + 10 * cuts.length := by
  have hf := buildCutChildFlags_cost G rooted.forest.parent cuts
  have hs := partitionSelectedEdges_cost G rooted.forest.parent
    (buildCutChildFlags G rooted.forest.parent cuts).val selected
  have hn : 1 ≤ G.n := by have hh := root.isLt; omega
  have ht := T.card_edges hn
  have hl : selected.length=T.edges.card := by rw [←hselected,List.toFinset_card_of_nodup nodup]
  rw [hl] at hs
  unfold buildRetainedOwnerTreePartition
  rw [Comp.bind_cost']
  change (buildCutChildFlags G rooted.forest.parent cuts).cost +
    (partitionSelectedEdges G rooted.forest.parent
      (buildCutChildFlags G rooted.forest.parent cuts).val selected).cost ≤ _
  omega

end SSSP.Local
