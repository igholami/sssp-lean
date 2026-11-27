import SSSP.Outer.StoredMacroNameMinima
set_option autoImplicit false
namespace SSSP.Outer
open scoped Classical

def StoredNameMatches {vertices edges names : ℕ}
    (edge : StoredOuterEdge vertices edges names) (idx : Fin names) : Prop :=
  edge.macroFlag=true ∧ edge.name=some idx

def StoredNameMinimumSpec {vertices edges names : ℕ}
    (records : List (StoredOuterEdge vertices edges names)) (idx : Fin names) : Option ℝ→Prop
  | none=>∀r∈records,¬StoredNameMatches r idx
  | some w=>(∃r∈records,StoredNameMatches r idx ∧ r.weight=w) ∧
      ∀r∈records,StoredNameMatches r idx→w≤r.weight

theorem storedNameMinimum_spec {vertices edges names : ℕ}
    (records : List (StoredOuterEdge vertices edges names)) (idx : Fin names) :
    StoredNameMinimumSpec records idx (storedNameMinimum records idx) := by
  induction records with
  | nil=>simp [storedNameMinimum,StoredNameMinimumSpec]
  | cons edge rest ih=>
    by_cases hm:StoredNameMatches edge idx
    · have hms:edge.macroFlag=true ∧ edge.name=some idx:=hm
      rw [storedNameMinimum,if_pos hms]
      cases hr:storedNameMinimum rest idx with
      | none=>
        simp only [hr,StoredNameMinimumSpec] at ih
        simp only [insertNameMinimum,StoredNameMinimumSpec]
        refine ⟨⟨edge,List.mem_cons_self,hm,rfl⟩,?_⟩
        intro r hmem hmatch
        rcases List.mem_cons.mp hmem with he|ht
        · exact (congrArg StoredOuterEdge.weight he).symm.le
        · exact False.elim (ih r ht hmatch)
      | some old=>
        simp only [hr,StoredNameMinimumSpec] at ih
        simp only [insertNameMinimum,StoredNameMinimumSpec]
        constructor
        · by_cases hw:edge.weight≤old
          · exact ⟨edge,List.mem_cons_self,hm,(min_eq_left hw).symm⟩
          · obtain ⟨r,hmr,hrm,hrw⟩:=ih.1
            exact ⟨r,List.mem_cons_of_mem _ hmr,hrm,hrw.trans (min_eq_right (le_of_not_ge hw)).symm⟩
        · intro r hmem hmatch
          rcases List.mem_cons.mp hmem with he|ht
          · exact (min_le_left _ _).trans_eq (congrArg StoredOuterEdge.weight he).symm
          · exact (min_le_right _ _).trans (ih.2 r ht hmatch)
    · have hms:¬(edge.macroFlag=true ∧ edge.name=some idx):=hm
      rw [storedNameMinimum,if_neg hms]
      cases hr:storedNameMinimum rest idx with
      | none=>
        simp only [hr,StoredNameMinimumSpec] at ih
        simp only [StoredNameMinimumSpec]
        intro r hmem hmatch
        rcases List.mem_cons.mp hmem with he|ht
        · exact hm (he ▸ hmatch)
        · exact ih r ht hmatch
      | some old=>
        simp only [hr,StoredNameMinimumSpec] at ih
        simp only [StoredNameMinimumSpec]
        refine ⟨?_,?_⟩
        · obtain ⟨r,hmr,hrm,hrw⟩:=ih.1
          exact ⟨r,List.mem_cons_of_mem _ hmr,hrm,hrw⟩
        · intro r hmem hmatch
          rcases List.mem_cons.mp hmem with he|ht
          · exact False.elim (hm (he ▸ hmatch))
          · exact ih.2 r ht hmatch
end SSSP.Outer
