import SSSP.Auxiliary.OwnerCellSemantics
import SSSP.Auxiliary.OwnerPendingLower
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Temporal and recursive invariants at the next cell frontier of a persistent
local evaluator, with the atom's lasting registration cap. -/
def OwnerCellReady (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (time : ℝ) (cap : WithTop ℝ) (st : OwnerLocalState D cert hmst I a) : Prop :=
  ∃ cuts ghost,
    StructInv (I.bundle a).onh cuts st (fun _ => False) ∧
    GhostInv (I.bundle a).onh st ghost (fun _ => False) ∧
    FeasInv (I.bundle a).onh [(auxRoot D cert,0)] st ∧
    CleanBefore st (I.localRoot a) time ∧
    (∀ w cp, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      ghost.clipPt w = some cp → cp ≤ time) ∧
    (∀ sl ex ps, st.status (I.localRoot a) = .live sl ex ps →
      (ghost.clipPt (I.localRoot a)).getD sl = time ∧ (time : WithTop ℝ) ≤ cap)

/-- The actual logged visit advances the frontier whenever the atom remains
within its lasting inclusive deadline. -/
theorem ownerCellReady_visit (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (lo hi : ℝ) (cap : WithTop ℝ) (st : OwnerLocalState D cert hmst I a)
    (hr : OwnerCellReady D cert hmst I a lo cap st)
    (hw : hi = lo + I.width (I.familyOf a)) (hc : (hi : WithTop ℝ) ≤ cap) :
    OwnerCellReady D cert hmst I a hi cap
      (visitNodeLogged (I.evalAux a)
        ((I.bundle a).onh.K - (I.bundle a).onh.forest.depth (I.localRoot a))
        (I.localRoot a) lo hi cap none (st,[])).val.1 := by
  obtain ⟨cuts,ghost,hs,hg,hf,hclean,hclip,hlive⟩ := hr
  obtain ⟨cuts',ghost',hf',hs',hg',hclean',hclip',hlive'⟩ :=
    ownerCell_local_semantics D cert hmst I a lo hi cap hw cuts st ghost hs hg hf hclean hclip hlive
  refine ⟨cuts',ghost',hs',hg',hf',?_,hclip',hlive'⟩
  intro x hx
  rcases hclean' x hx with h | h
  · exact h
  · exact le_of_lt (lt_of_le_of_lt hc h)

/-- A feasible nonretroactive outside offer preserves the existing clipped
frontier and its original ghost witnesses. -/
theorem ownerCellReady_decrease (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (time : ℝ) (cap : WithTop ℝ) (st : OwnerLocalState D cert hmst I a)
    (hr : OwnerCellReady D cert hmst I a time cap st)
    (x : Fin (I.bundle a).cap.D.N) (value : ℝ) (ht : time ≤ value)
    (hv : targetDist (auxGraph D cert).toMultigraph [(auxRoot D cert,0)]
      ((I.bundle a).cap.D.proj x) ≤ (value : WithTop ℝ)) :
    OwnerCellReady D cert hmst I a time cap (decreaseLeaf x (value : WithTop ℝ) st).val := by
  obtain ⟨cuts,ghost,hs,hg,hf,hclean,hclip,hlive⟩ := hr
  refine ⟨cuts,ghost,(decreaseLeaf_spec hs _ _).1,
    (decreaseLeaf_ghost_pot hs hg _ _).1,decreaseLeaf_feas hs hf _ _ hv,
    decreaseLeaf_cleanBefore hs (I.localRoot a) time hclean x value ht,hclip,?_⟩
  intro sl ex ps h
  rw [decreaseLeaf_status_eq] at h
  exact hlive sl ex ps h

/-- A completely unopened atom enters its first cell with empty clip ghosts. -/
theorem ownerCellReady_unopened (I : OwnerSchedulerIndex D cert hmst) (a : Fin I.A)
    (time : ℝ) (cap : WithTop ℝ) (st : OwnerLocalState D cert hmst I a)
    (cuts : Finset ℕ) (hs : StructInv (I.bundle a).onh cuts st (fun _ => False))
    (hf : FeasInv (I.bundle a).onh [(auxRoot D cert,0)] st)
    (hu : ∀ X, st.status X = .unopened) (hc : CleanBefore st (I.localRoot a) time) :
    OwnerCellReady D cert hmst I a time cap st := by
  let ghost : GhostState (I.bundle a).onh :=
    {clipPt := fun _ => none, regd := fun _ => false, unregBound := fun _ _ _ => 0}
  refine ⟨cuts,ghost,hs,?_,hf,hc,?_,?_⟩
  · constructor
    · intro u w h hp; rfl
    · intro X lo ex ps hnot h
      rw [hu X] at h
      cases h
  · intro w cp hw h
    cases h
  · intro sl ex ps h
    rw [hu _] at h
    cases h

end SSSP.Auxiliary
