import SSSP.Auxiliary.OwnerTreeGapCorrectness

/-! Filter reduced edges using retained LCA and root-distance tables. Signed
distance registers are compared by additions; tree distances are specifications. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} (T : SpanningTree G.toMultigraph) (root : Fin G.n)
  (index : TreeQueryIndex (rootedTreeAsForest (rootedOfTree T root)))
  (distance : Fin G.n → ℝ)

theorem rootedReduction_lca_exists (u v : Fin G.n) :
    ∃c,(rootedTreeAsForest (rootedOfTree T root)).lca u v=some c := by
  let F := rootedTreeAsForest (rootedOfTree T root)
  have hr : ∀x,F.IsAncestor root x := fun x =>
    (rootedTreeAsForest_ancestor _ _ _).mpr (rootedOfTree_isAncestor_root T root x)
  have hs := (F.sameComponent_iff_exists_common u v).mpr ⟨root,hr u,hr v⟩
  have hn : F.lca u v≠none := fun he => (F.lca_eq_none_iff u v).mp he hs
  exact Option.ne_none_iff_exists'.mp hn

noncomputable def readStoredReductionDecision (e : Fin G.m) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (G.u e)) fun u =>
  Comp.bind (Comp.emit .arrayRead (G.v e)) fun v =>
  Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight =>
  Comp.bind (readSignedTreeGap index distance u v) fun gap =>
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
    Comp.signedLe (weight,zero) gap

theorem readStoredReductionDecision_val (hd : ∀v,distance v=D_T T root v) (e : Fin G.m) :
    (readStoredReductionDecision T root index distance e).val=keepReducedEdge G T e := by
  apply Bool.eq_iff_iff.mpr
  simp only [readStoredReductionDecision,Comp.bind_val',Comp.emit_val]
  rw [Comp.signedLe_val]
  obtain ⟨c,hc⟩ := rootedReduction_lca_exists T root (G.u e) (G.v e)
  rw [readSignedTreeGap_treeDistance T root index distance hd _ _ c hc]
  simp only [Comp.SignedReal.val,sub_zero,keepReducedEdge,decide_eq_true_eq]

theorem readStoredReductionDecision_cost (e : Fin G.m) :
    (readStoredReductionDecision T root index distance e).cost≤20*treeQueryOverhead+14 := by
  have hg := readSignedTreeGap_cost index distance (G.u e) (G.v e)
  simp only [readStoredReductionDecision,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
    Comp.signedLe_cost]
  omega

noncomputable def collectStoredReducedEdges : List (Fin G.m) → Comp (List (Fin G.m))
  | [] => Comp.pure []
  | e::rest =>
    Comp.bind (readStoredReductionDecision T root index distance e) fun keep =>
    Comp.bind (Comp.emit .branch keep) fun keep =>
    Comp.bind (collectStoredReducedEdges rest) fun tail =>
      if keep then Comp.emit .arrayWrite (e::tail) else Comp.pure tail

theorem collectStoredReducedEdges_val (hd : ∀v,distance v=D_T T root v) (edges : List (Fin G.m)) :
    (collectStoredReducedEdges T root index distance edges).val=edges.filter (keepReducedEdge G T) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [collectStoredReducedEdges,Comp.bind_val',readStoredReductionDecision_val T root index distance hd,
      Comp.emit_val,ih,List.filter_cons]
    cases keepReducedEdge G T e <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_val,Comp.pure_val]

theorem collectStoredReducedEdges_cost (edges : List (Fin G.m)) :
    (collectStoredReducedEdges T root index distance edges).cost≤(20*treeQueryOverhead+16)*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have he := readStoredReductionDecision_cost T root index distance e
    simp only [collectStoredReducedEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases (readStoredReductionDecision T root index distance e).val <;>
      simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost,List.length_cons,Nat.mul_succ] <;> omega

noncomputable def buildStoredReductionFilter (hd : ∀v,distance v=D_T T root v) :
    Comp {edges : List (Fin G.m) //edges=reducedEdgeList G T} :=
  let edges := collectStoredReducedEdges T root index distance (List.finRange G.m)
  {val:=⟨edges.val,collectStoredReducedEdges_val T root index distance hd _⟩,trace:=edges.trace}

theorem buildStoredReductionFilter_cost (hd : ∀v,distance v=D_T T root v) :
    (buildStoredReductionFilter T root index distance hd).cost≤(20*treeQueryOverhead+16)*G.m := by
  exact (collectStoredReducedEdges_cost T root index distance (List.finRange G.m)).trans_eq
    (congrArg ((20*treeQueryOverhead+16)*·) (List.length_finRange (n:=G.m)))

end SSSP.Local
