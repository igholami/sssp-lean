import SSSP.Local.OwnerCorridorConstruction

/-! Finite-set maximum/tie specifications used only in corridor proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : Multigraph}

def CorridorMaximum (G : Multigraph) (chosen : Fin G.m) (edges : Finset (Fin G.m)) : Prop :=
  chosen∈edges ∧(∀e∈edges,G.w e≤G.w chosen) ∧(∀e∈edges,G.w e=G.w chosen→chosen.val≤e.val)

 theorem corridorMaximum_singleton (edge : Fin G.m) : CorridorMaximum G edge {edge} :=by
  refine ⟨Finset.mem_singleton_self _,?_,?_⟩
  · intro e member
    have same:=Finset.mem_singleton.mp member
    subst e
    exact le_rfl
  · intro e member weight
    have same:=Finset.mem_singleton.mp member
    subst e
    exact le_rfl

 theorem corridorMaximum_merge (left right chosen : Fin G.m) (rest : Finset (Fin G.m))
    (maximum : CorridorMaximum G chosen (insert (betterCorridorEdge G left right) rest)) :
    CorridorMaximum G chosen (insert left (insert right rest)) :=by
  obtain ⟨selected,lb,rb,ltie,rtie⟩:=betterCorridorEdge_spec G left right
  have chosenBound:=maximum.2.1 _ (Finset.mem_insert_self _ _)
  refine ⟨?_,?_,?_⟩
  · rcases Finset.mem_insert.mp maximum.1 with same|member
    · subst chosen
      rcases selected with same|same
      · rw [same];exact Finset.mem_insert_self _ _
      · rw [same];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem member)
  · intro e member
    rcases Finset.mem_insert.mp member with rfl|member
    · exact lb.trans chosenBound
    · rcases Finset.mem_insert.mp member with rfl|member
      · exact rb.trans chosenBound
      · exact maximum.2.1 e (Finset.mem_insert_of_mem member)
  · intro e member weight
    rcases Finset.mem_insert.mp member with same|member
    · subst e
      have eqWeight : G.w (betterCorridorEdge G left right)=G.w chosen:=le_antisymm chosenBound (by rw [←weight];exact lb)
      exact (maximum.2.2 _ (Finset.mem_insert_self _ _) eqWeight).trans (ltie (weight.trans eqWeight.symm))
    · rcases Finset.mem_insert.mp member with same|member
      · subst e
        have eqWeight : G.w (betterCorridorEdge G left right)=G.w chosen:=le_antisymm chosenBound (by rw [←weight];exact rb)
        exact (maximum.2.2 _ (Finset.mem_insert_self _ _) eqWeight).trans (rtie (weight.trans eqWeight.symm))
      · exact maximum.2.2 e (Finset.mem_insert_of_mem member) weight

end SSSP.Local
