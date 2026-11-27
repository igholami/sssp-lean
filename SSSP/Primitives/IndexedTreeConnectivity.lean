import SSSP.Primitives.MST

/-! Restrict a disjoint family of selected-edge closures to one retained graph. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {V : Type*} {k : ℕ} (graphs : Fin k→Multigraph)
  (selected : ∀B,Finset (Fin (graphs B).m)) (embed : ∀B,Fin (graphs B).n→V)

 def indexedSelectedStep (P : ℝ→Prop) (u v : V) : Prop :=
  ∃B i j e,e∈selected B ∧ (graphs B).EdgeStep i j e ∧embed B i=u ∧embed B j=v ∧P ((graphs B).w e)

 theorem indexedSelectedReachable_iff (owner : V→Fin k)
    (correct : ∀B i,owner (embed B i)=B) (injective : ∀B,Function.Injective (embed B))
    (P : ℝ→Prop) (B : Fin k) (i j : Fin (graphs B).n) :
    ReachableIn (graphs B) ((selected B).filter (fun e =>P ((graphs B).w e))) i j ↔
      Relation.ReflTransGen (indexedSelectedStep graphs selected embed P) (embed B i) (embed B j) := by
  constructor
  · rintro ⟨walk,uses⟩
    induction walk with
    | nil => exact .refl
    | cons e hs rest ih =>
      have he := Finset.mem_filter.mp uses.1
      exact Relation.ReflTransGen.head ⟨B,_,_,e,he.1,hs,rfl,rfl,he.2⟩ (ih uses.2)
  · intro path
    have restrict : ∀{u v : V},Relation.ReflTransGen (indexedSelectedStep graphs selected embed P) u v →
        ∀i j : Fin (graphs B).n,embed B i=u→embed B j=v→
          ReachableIn (graphs B) ((selected B).filter (fun e =>P ((graphs B).w e))) i j := by
      intro u v reach
      induction reach with
      | refl =>
        intro i j hi hj
        have eq := injective B (hi.trans hj.symm)
        subst j
        exact reachableIn_refl _ _
      | @tail v w reach step ih =>
        intro i j hi hj
        obtain ⟨C,a,c,e,he,hs,ha,hc,hw⟩ := step
        have blockEq : C=B := (correct C c).symm.trans (by rw [hc,←hj];exact correct B j)
        subst C
        have cj : c=j := injective B (hc.trans hj.symm)
        subst c
        exact reachableIn_trans (ih i a hi ha) (reachableIn_of_edge (Finset.mem_filter.mpr ⟨he,hw⟩) hs)
    exact restrict path i j rfl rfl
end SSSP.Primitives
