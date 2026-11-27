import SSSP.Local.RetainedOwnerParentRead

/-! A validated nonroot cursor can decode its parent without a second branch.
The original rooting certificate proves the code is positive; it is not an
assumption about operations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

@[inline] def readOwnerParentNonroot (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) : Comp (Fin G.n) :=
  (input.readParentCode v).bindCertified fun code code_eq=>
    have valid : 0<code ∧code≤G.n :=by
      rw [code_eq,input.readParentCode_spec]
      cases parent : (rootedOfTree T root).parent v with
      | none=>exact False.elim (nonroot ((treeParent_eq_none_iff T root v).mp parent))
      | some p=>simp
    (Comp.wordSub code 1).bindCertified fun offset offset_eq=>
      Comp.pure ⟨offset,by rw [offset_eq,Comp.wordSub_val];omega⟩

 theorem readOwnerParentNonroot_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) : (readOwnerParentNonroot input v nonroot).cost=5 :=by
  simp only [readOwnerParentNonroot,Comp.bindCertified_cost,RetainedMSTSelectionInput.readParentCode_cost,
    Comp.wordSub_cost,Comp.pure_cost]

 theorem readOwnerParentNonroot_val (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) (nonroot : v≠root) :
    (rootedOfTree T root).parent v=some (readOwnerParentNonroot input v nonroot).val :=by
  cases parent : (rootedOfTree T root).parent v with
  | none=>exact False.elim (nonroot ((treeParent_eq_none_iff T root v).mp parent))
  | some p=>
      have same : (readOwnerParentNonroot input v nonroot).val=p :=by
        apply Fin.ext
        simp only [readOwnerParentNonroot,Comp.bindCertified_val,Comp.pure_val,Comp.wordSub_val,
          input.readParentCode_spec,parent,Nat.add_sub_cancel]
      rw [same]

end SSSP.Local
