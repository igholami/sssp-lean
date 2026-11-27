import SSSP.Local.RetainedMSTSelectionInput
import SSSP.Model.ControlPrimitives
import SSSP.Model.CertifiedBind

/-! Decode an actual zero/successor parent code. Canonical rooted parents
occur only in the erased decoding certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem codeBound (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n)
    (code : ℕ) (same : code=(input.readParentCode v).val) : code≤G.n :=by
  rw [same,input.readParentCode_spec]
  cases (rootedOfTree T root).parent v with
  | none=>simp
  | some p=>simp

@[inline] def readOwnerParent (input : RetainedMSTSelectionInput G T root capacity live)
    (v : Fin G.n) : Comp (Option (Fin G.n)) :=
  (input.readParentCode v).bindCertified fun code code_eq=>
  (Comp.wordZeroGuard code).bindCertified fun empty empty_eq=>
    if zero : empty=true then Comp.pure none else
      have positive : 0<code :=by
        rw [empty_eq,Comp.wordZeroGuard_val] at zero
        simp only [decide_eq_true_eq] at zero
        omega
      (Comp.wordSub code 1).bindCertified fun offset offset_eq=>
        Comp.pure (some ⟨offset,by
          have upper:=codeBound input v code code_eq
          rw [offset_eq,Comp.wordSub_val]
          omega⟩)

 theorem readOwnerParent_cost (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) :
    (readOwnerParent input v).cost≤7 :=by
  unfold readOwnerParent
  simp only [Comp.bindCertified_cost,RetainedMSTSelectionInput.readParentCode_cost,Comp.wordZeroGuard_cost]
  split
  · simp only [Comp.pure_cost];omega
  · simp only [Comp.bindCertified_cost,Comp.wordSub_cost,Comp.pure_cost];omega

 theorem readOwnerParent_val (input : RetainedMSTSelectionInput G T root capacity live) (v : Fin G.n) :
    (readOwnerParent input v).val=(rootedOfTree T root).parent v :=by
  unfold readOwnerParent
  simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val]
  cases parent : (rootedOfTree T root).parent v with
  | none=>simp only [input.readParentCode_spec,parent,decide_true,↓reduceDIte,Comp.pure_val]
  | some p=>
      simp only [input.readParentCode_spec,parent,Nat.add_one_ne_zero,decide_false,Bool.false_eq_true,
        ↓reduceDIte,Comp.bindCertified_val,Comp.pure_val,Comp.wordSub_val,Nat.add_sub_cancel]

end SSSP.Local
