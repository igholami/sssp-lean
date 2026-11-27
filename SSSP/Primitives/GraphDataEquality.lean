import SSSP.Model.Graph

/-! Graph certificates do not distinguish identical stored graph data. -/
set_option autoImplicit false
namespace SSSP.Model.Multigraph

theorem eq_of_stored_data {A B : Multigraph} (hn : A.n=B.n) (hm : A.m=B.m)
    (hu : HEq A.u B.u) (hv : HEq A.v B.v) (hw : HEq A.w B.w) (ha : HEq A.adj B.adj) : A=B := by
  cases A
  cases B
  dsimp only at hn hm hu hv hw ha
  cases hn
  cases hm
  cases hu
  cases hv
  cases hw
  cases ha
  rfl

theorem finFunction_heq {n1 n2 m1 m2 : ℕ} (hn : n1=n2) (hm : m1=m2)
    (f : Fin m1 → Fin n1) (g : Fin m2 → Fin n2)
    (h : ∀i,Fin.cast hn (f i)=g (Fin.cast hm i)) : HEq f g := by
  cases hn
  cases hm
  exact heq_of_eq (funext h)

theorem finRealFunction_heq {m1 m2 : ℕ} (hm : m1=m2)
    (f : Fin m1 → ℝ) (g : Fin m2 → ℝ)
    (h : ∀i,f i=g (Fin.cast hm i)) : HEq f g := by
  cases hm
  exact heq_of_eq (funext h)

theorem eq_of_ordered_arrays {A B : Multigraph} (hn : A.n=B.n) (hm : A.m=B.m)
    (hu : HEq A.u B.u) (hv : HEq A.v B.v) (hw : HEq A.w B.w)
    (ha : A.adj=fun x => (List.finRange A.m).filter (fun e => decide (A.u e=x ∨ A.v e=x)))
    (hb : B.adj=fun x => (List.finRange B.m).filter (fun e => decide (B.u e=x ∨ B.v e=x))) : A=B := by
  apply eq_of_stored_data hn hm hu hv hw
  cases A
  cases B
  dsimp only at hn hm hu hv hw ha hb
  cases hn
  cases hm
  cases hu
  cases hv
  cases hw
  exact heq_of_eq (ha.trans hb.symm)

end SSSP.Model.Multigraph
