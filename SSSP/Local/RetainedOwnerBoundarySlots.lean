import SSSP.Local.RetainedOwnerBoundaryRecords

/-! The paper's at-most-two-neighbors argument for the physical two slots.
The finite neighbor set is used only in these erased preservation proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}
namespace BoundaryState
variable {input : RetainedMSTSelectionInput G T root capacity live}

def ValidSlots (state : BoundaryState input) (component : Fin G.n) (neighbors : Finset (Fin G.n)) : Prop :=
  (state.firstValue component=0 ∧state.secondValue component=0) ∨
    ∃p∈neighbors,state.firstValue component=p.val+1 ∧
      (state.secondValue component=0 ∨∃q∈neighbors,q≠p ∧state.secondValue component=q.val+1)

def HasPivot (state : BoundaryState input) (component pivot : Fin G.n) : Prop :=
  state.firstValue component=pivot.val+1 ∨state.secondValue component=pivot.val+1
end BoundaryState

private theorem member_of_two (neighbors : Finset (Fin G.n)) (card : neighbors.card≤2)
    (p q r : Fin G.n) (hp : p∈neighbors) (hq : q∈neighbors) (hr : r∈neighbors) (different : p≠q) :
    r=p ∨r=q :=by
  have subset : ({p,q} : Finset (Fin G.n))⊆neighbors :=by
    intro z member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl <;> assumption
  have pairCard : ({p,q} : Finset (Fin G.n)).card=2 :=by simp [different]
  have equality : ({p,q} : Finset (Fin G.n))=neighbors:=Finset.eq_of_subset_of_card_le subset (by rw [pairCard];exact card)
  rw [←equality] at hr
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hr

 theorem recordBoundary_valid (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child : Fin G.n) (neighbors : Finset (Fin G.n))
    (valid : state.ValidSlots component neighbors) (member : pivot∈neighbors) :
    (recordBoundary input state component pivot child).val.ValidSlots component neighbors :=by
  unfold BoundaryState.ValidSlots at valid ⊢
  rw [recordBoundary_first,recordBoundary_second]
  simp only [↓reduceIte]
  rcases valid with empty|⟨p,hp,first,second⟩
  · right
    refine ⟨pivot,member,?_,Or.inl ?_⟩
    · simp only [empty.1,↓reduceIte]
    · simp only [empty.1,true_or,↓reduceIte,empty.2]
  · have nonzero : state.firstValue component≠0:=by rw [first];omega
    by_cases duplicate : p=pivot
    · subst p
      right
      refine ⟨pivot,member,?_,?_⟩
      · simp only [nonzero,first,Nat.add_one_ne_zero,↓reduceIte,ite_self]
      · simpa only [nonzero,first,Nat.add_one_ne_zero,false_or,true_or,or_true,↓reduceIte] using second
    · right
      refine ⟨p,hp,?_,Or.inr ⟨pivot,member,Ne.symm duplicate,?_⟩⟩
      · simp only [nonzero,first,Nat.add_one_ne_zero,↓reduceIte,ite_self]
      · have neq : state.firstValue component≠pivot.val+1 :=by
          rw [first]
          exact fun same=>duplicate (Fin.ext (by omega))
        simp only [nonzero,neq,false_or,↓reduceIte]

 theorem recordBoundary_covers (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BoundaryState input) (component pivot child r : Fin G.n) (neighbors : Finset (Fin G.n))
    (card : neighbors.card≤2) (valid : state.ValidSlots component neighbors)
    (member : pivot∈neighbors) (old : state.HasPivot component r ∨r=pivot) :
    (recordBoundary input state component pivot child).val.HasPivot component r :=by
  unfold BoundaryState.ValidSlots at valid
  unfold BoundaryState.HasPivot at old ⊢
  rw [recordBoundary_first,recordBoundary_second]
  simp only [↓reduceIte]
  rcases valid with empty|⟨p,hp,first,second⟩
  · have same : r=pivot :=by
      rcases old with impossible|same
      · rcases impossible with impossible|impossible
        · rw [empty.1] at impossible;omega
        · rw [empty.2] at impossible;omega
      · exact same
    subst r
    left
    simp only [empty.1,↓reduceIte]
  · have nonzero : state.firstValue component≠0:=by rw [first];omega
    by_cases duplicate : p=pivot
    · simp only [nonzero,↓reduceIte]
      have same : state.firstValue component=pivot.val+1:=by simpa only [duplicate] using first
      simp only [same,false_or,true_or,↓reduceIte]
      rcases old with old|old
      · simpa only [same] using old
      · left;simpa only [old] using same
    · have hr : r∈neighbors :=by
        rcases old with old|same
        · rcases old with seen|seen
          · have rp : r=p:=Fin.ext (by omega)
            simpa only [rp] using hp
          · rcases second with zero|⟨q,hq,neq,second⟩
            · omega
            · have rq : r=q:=Fin.ext (by omega)
              simpa only [rq] using hq
        · simpa only [same] using member
      have choices:=member_of_two neighbors card p pivot r hp member hr duplicate
      have neq : state.firstValue component≠pivot.val+1 :=by rw [first];exact fun same=>duplicate (Fin.ext (by omega))
      simp only [nonzero,neq,false_or,↓reduceIte]
      rcases choices with same|same
      · left;simpa only [same] using first
      · right;rw [same]

end SSSP.Local.RetainedOwnerResidual
