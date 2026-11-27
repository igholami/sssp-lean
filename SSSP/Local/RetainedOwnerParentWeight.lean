import SSSP.Local.RetainedMSTSelectionInput

/-! Read the original ID and weight of a nonroot parent edge from the actual
rooting and readonly graph columns. The returned pair is two scalar registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] noncomputable def readOwnerParentWeight (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) : Comp (Fin G.m×ℝ) :=
  (input.readParentEdge v).bindCertified fun code code_eq=>
    have nonzero : code≠0 :=by
      have spec:=input.parentEdge_root v
      change input.parentEdge.cells[v.val]'(by rw [input.parentEdge.size_eq];exact v.isLt)=0 ↔v=root at spec
      rw [code_eq,RetainedMSTSelectionInput.readParentEdge,readRetainedScalar_val]
      exact mt spec.mp nonroot
    have upper : code≤G.m :=by
      rw [code_eq,RetainedMSTSelectionInput.readParentEdge,readRetainedScalar_val,←input.graph.mWord_eq]
      exact input.parentEdge_bound v
    (Comp.wordSub code 1).bindCertified fun edge edge_eq=>
      let id : Fin G.m:=⟨edge,by rw [edge_eq,Comp.wordSub_val];omega⟩
      Comp.bind (input.graph.readWeight id) fun weight=>Comp.pure (id,weight)

 theorem readOwnerParentWeight_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) : (readOwnerParentWeight input v nonroot).cost=9 :=by
  unfold readOwnerParentWeight
  simp only [Comp.bindCertified_cost,RetainedMSTSelectionInput.readParentEdge_cost,
    Comp.wordSub_cost,Comp.bind_cost',ReadonlyGraphInput.readWeight_cost,Comp.pure_cost]

 theorem readOwnerParentWeight_weight (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) :
    (readOwnerParentWeight input v nonroot).val.2=G.w (readOwnerParentWeight input v nonroot).val.1 :=by
  unfold readOwnerParentWeight
  simp only [Comp.bindCertified_val,Comp.bind_val',Comp.pure_val,ReadonlyGraphInput.readWeight_val]

 theorem readOwnerParentWeight_edge (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) :
    let e:=(readOwnerParentWeight input v nonroot).val.1
    e∈T.edges ∧∃p : Fin G.n,(rootedOfTree T root).parent v=some p ∧G.EdgeStep v p e :=by
  apply input.parentEdge_spec v
  have nonzero : input.parentEdge.cells[v.val]'(by rw [input.parentEdge.size_eq];exact v.isLt)≠0:=
    mt (input.parentEdge_root v).mp nonroot
  change _=((readOwnerParentWeight input v nonroot).val.1).val+1
  unfold readOwnerParentWeight
  simp only [Comp.bindCertified_val,Comp.bind_val',Comp.pure_val,Comp.wordSub_val,
    RetainedMSTSelectionInput.readParentEdge,readRetainedScalar_val]
  omega

end SSSP.Local
