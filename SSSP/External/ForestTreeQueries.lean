import SSSP.External.StaticTreeQueries
import SSSP.Primitives.ParentOrder

set_option autoImplicit false
namespace SSSP.External
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem parentChildrenList_val {n : ℕ} (parent : Fin n → Option (Fin n))
    (vs : List (Fin n)) (p : Fin n) :
    (((vs.filterMap fun v => (parent v).map fun q => (q,v)).filter
      fun e => decide (e.1 = p)).map Prod.snd) =
        vs.filter (fun v => decide (parent v = some p)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases hp : parent v with
    | none => simp [hp,ih]
    | some q => by_cases he : q = p <;> simp [hp,he,ih]

noncomputable def buildStaticTreeInput {n : ℕ} (F : RootedForest n) :
    Comp (StaticTreeInput F) := by
  let arcs := collectParentArcs F.parent (List.finRange n)
  let adj := buildDirectedAdjacency Prod.fst Prod.snd arcs.val
  have hv : ∀ p, adj.val p = (List.finRange n).filter (fun v => decide (F.parent v = some p)) := by
    intro p
    dsimp only [adj]
    rw [buildDirectedAdjacency_val]
    dsimp only [arcs]
    rw [collectParentArcs_val,parentChildrenList_val]
  have hs : (∑ p : Fin n, (adj.val p).length) ≤ n := by
    dsimp only [adj]
    simp_rw [buildDirectedAdjacency_val]
    rw [directedAdjacency_sum_length]
    have hlen := List.length_filterMap_le (fun v => (F.parent v).map fun q => (q,v)) (List.finRange n)
    rw [collectParentArcs_val]
    simpa only [List.length_finRange] using hlen
  exact { val := {
            children := adj.val
            children_mem := by intro p v; rw [hv p]; simp
            children_nodup := fun p => by rw [hv p]; exact (List.nodup_finRange n).filter _
            children_size := hs }
          trace := arcs.trace ++ adj.trace }

theorem buildStaticTreeInput_cost {n : ℕ} (F : RootedForest n) :
    (buildStaticTreeInput F).cost ≤ 7 * n := by
  let arcs := collectParentArcs F.parent (List.finRange n)
  have ha := collectParentArcs_cost F.parent (List.finRange n)
  have hd := buildDirectedAdjacency_cost Prod.fst Prod.snd arcs.val
  have hl : arcs.val.length ≤ n := by
    dsimp only [arcs]
    rw [collectParentArcs_val]
    simpa only [List.length_finRange] using
      List.length_filterMap_le (fun v => (F.parent v).map fun q => (q,v)) (List.finRange n)
  simp only [List.length_finRange] at ha
  change (arcs.trace ++ (buildDirectedAdjacency Prod.fst Prod.snd arcs.val).trace).length ≤ _
  rw [List.length_append]
  change arcs.cost + (buildDirectedAdjacency Prod.fst Prod.snd arcs.val).cost ≤ _
  change arcs.cost ≤ _ at ha
  omega

structure ForestTreeIndex {n : ℕ} (F : RootedForest n) where
  lca : staticLCA.State F.augment
  la : staticLA.State F.augment

noncomputable def buildForestTreeIndex {n : ℕ} (F : RootedForest n) :
    Comp (ForestTreeIndex F) :=
  Comp.bind (buildStaticTreeInput F.augment) fun input =>
    Comp.bind (staticLCA.build F.augment input (Fin.last n) F.augment_parent_last
      F.augment_isAncestor_last) fun lca =>
        Comp.bind (staticLA.build F.augment input (Fin.last n) F.augment_parent_last
          F.augment_isAncestor_last) fun la => Comp.pure ⟨lca,la⟩

noncomputable def treePreprocessingConstant : ℕ :=
  7 + staticLCA.preprocessingConstant + staticLA.preprocessingConstant

theorem buildForestTreeIndex_cost {n : ℕ} (F : RootedForest n) :
    (buildForestTreeIndex F).cost ≤ treePreprocessingConstant * (n + 1) := by
  have hi := buildStaticTreeInput_cost F.augment
  let input := (buildStaticTreeInput F.augment).val
  have hlca := staticLCA.build_cost F.augment input (Fin.last n) F.augment_parent_last
    F.augment_isAncestor_last
  have hla := staticLA.build_cost F.augment input (Fin.last n) F.augment_parent_last
    F.augment_isAncestor_last
  unfold buildForestTreeIndex
  simp only [Comp.bind_cost',Comp.pure_cost,add_zero]
  change (buildStaticTreeInput F.augment).cost +
    ((staticLCA.build F.augment input (Fin.last n) F.augment_parent_last F.augment_isAncestor_last).cost +
      (staticLA.build F.augment input (Fin.last n) F.augment_parent_last F.augment_isAncestor_last).cost) ≤ _
  unfold treePreprocessingConstant
  nlinarith

noncomputable def decodeAugmentedNode {n : ℕ} (node : Option (Fin (n + 1))) :
    Comp (Option (Fin n)) :=
  Comp.bind (Comp.emit .branch node) fun candidate =>
    match candidate with
    | none => Comp.pure none
    | some v => Comp.bind (Comp.emit .wordCmp (decide (v.val < n))) fun small =>
        Comp.bind (Comp.emit .branch small) fun _ =>
          Comp.pure (if h : v.val < n then some ⟨v.val,h⟩ else none)

@[simp] theorem decodeAugmentedNode_castSucc {n : ℕ} (v : Fin n) :
    (decodeAugmentedNode (some (Fin.castSucc v))).val = some v := by
  simp [decodeAugmentedNode,Comp.bind_val',Comp.emit_val,Comp.pure_val,v.isLt]

@[simp] theorem decodeAugmentedNode_last (n : ℕ) :
    (decodeAugmentedNode (some (Fin.last n))).val = none := by
  simp [decodeAugmentedNode,Comp.bind_val',Comp.emit_val,Comp.pure_val]

theorem decodeAugmentedNode_cost {n : ℕ} (node : Option (Fin (n + 1))) :
    (decodeAugmentedNode node).cost ≤ 3 := by
  cases node <;> simp [decodeAugmentedNode,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

noncomputable def ForestTreeIndex.queryLCA {n : ℕ} {F : RootedForest n}
    (index : ForestTreeIndex F) (u v : Fin n) : Comp (Option (Fin n)) :=
  Comp.bind (staticLCA.query index.lca (Fin.castSucc u) (Fin.castSucc v)) decodeAugmentedNode

theorem ForestTreeIndex.queryLCA_correct {n : ℕ} {F : RootedForest n}
    (index : ForestTreeIndex F) (u v : Fin n) :
    (index.queryLCA u v).val = F.lca u v := by
  unfold ForestTreeIndex.queryLCA
  simp only [Comp.bind_val',staticLCA.query_correct]
  by_cases hs : F.sameComponent u v
  · rw [F.augment_lca_same u v hs]
    cases hv : F.lca u v with
    | none => simp [decodeAugmentedNode]
    | some w => simp
  · rw [F.augment_lca_diff u v hs,decodeAugmentedNode_last]
    exact ((F.lca_eq_none_iff u v).mpr hs).symm

theorem ForestTreeIndex.queryLCA_cost {n : ℕ} {F : RootedForest n}
    (index : ForestTreeIndex F) (u v : Fin n) :
    (index.queryLCA u v).cost ≤ staticLCA.queryConstant + 3 := by
  have h := staticLCA.query_cost index.lca (Fin.castSucc u) (Fin.castSucc v)
  have hd := decodeAugmentedNode_cost
    (staticLCA.query index.lca (Fin.castSucc u) (Fin.castSucc v)).val
  unfold ForestTreeIndex.queryLCA
  rw [Comp.bind_cost']
  omega

noncomputable def ForestTreeIndex.queryLA {n : ℕ} {F : RootedForest n}
    (index : ForestTreeIndex F) (v : Fin n) (d : ℕ) (hd : d ≤ F.depth v) : Comp (Fin n) :=
  Comp.bind (Comp.emit .wordAdd (⟨d + 1,rfl⟩ : {x : ℕ // x = d + 1})) fun target =>
    have htarget : target.val ≤ F.augment.depth (Fin.castSucc v) := by
      rw [target.property,F.augment_depth_castSucc]
      omega
    Comp.bind (staticLA.query index.la (Fin.castSucc v) target.val htarget) fun answer =>
      Comp.bind (Comp.emit .wordCmp (decide (answer.val < n))) fun inside =>
        Comp.bind (Comp.emit .branch inside) fun _ =>
          Comp.pure (if h : answer.val < n then ⟨answer.val,h⟩ else v)

theorem ForestTreeIndex.queryLA_correct {n : ℕ} {F : RootedForest n}
    (index : ForestTreeIndex F) (v : Fin n) (d : ℕ) (hd : d ≤ F.depth v) :
    (index.queryLA v d hd).val = F.ancestorAt v d := by
  unfold ForestTreeIndex.queryLA
  simp only [Comp.bind_val',Comp.emit_val,Comp.pure_val,staticLA.query_correct,
    F.augment_ancestorAt_castSucc v hd]
  simp [(F.ancestorAt v d).isLt]

theorem ForestTreeIndex.queryLA_cost {n : ℕ} {F : RootedForest n}
    (index : ForestTreeIndex F) (v : Fin n) (d : ℕ) (hd : d ≤ F.depth v) :
    (index.queryLA v d hd).cost ≤ staticLA.queryConstant + 3 := by
  have htarget : d + 1 ≤ F.augment.depth (Fin.castSucc v) := by
    rw [F.augment_depth_castSucc]
    omega
  have h := staticLA.query_cost index.la (Fin.castSucc v) (d + 1) htarget
  unfold ForestTreeIndex.queryLA
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]
  omega

end SSSP.External
