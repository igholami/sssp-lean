import SSSP.Evaluation.ProtectedContracts
import SSSP.Evaluation.PortionTopology

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- A covered list of completed pieces completes the parent portion. -/
theorem protectedBefore_of_done_all {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) {X : Fin ONH.K} (hXI : ONH.isInternal X = true)
    (v : ℝ) (cuts : Finset ℕ) (doneRev : List (EvalPiece ONH.K))
    (hpv : PiecesValid ONH X cuts st doneRev.reverse)
    (hlife : ProtectedLifecycle H ONH st)
    (hdone : ProtectedDone H ONH st X v doneRev) :
    ProtectedBefore H ONH st X v := by
  intro y hp hy htime
  obtain ⟨c, hpc, hcy⟩ := child_below_of_internal ONH hXI hy
  rcases hpv.cover c hpc with hret | hreg | ⟨lo, hi, hrun, hlow, hhigh⟩
  · exact hlife.retired_complete c hret y hp hcy
  · exact hdone (.reg c) (List.mem_reverse.mp hreg) y hp hcy htime
  · exact hdone (.unreg lo hi) (List.mem_reverse.mp hrun) y hp
      ⟨c, hpc, hlow, hhigh, hcy⟩ htime

end SSSP.Evaluation

namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives

/-- Any child preceding the cursor is complete in the current portion. -/
theorem protectedBefore_earlier_child {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (st : EvalState ONH hN) (X : Fin ONH.K) (v : ℝ) (cuts : Finset ℕ)
    (doneRev : List (EvalPiece ONH.K)) (head : EvalPiece ONH.K)
    (rest : List (EvalPiece ONH.K))
    (hpv : PiecesValid ONH X cuts st (doneRev.reverse ++ head :: rest))
    (hlife : ProtectedLifecycle H ONH st)
    (hdone : ProtectedDone H ONH st X v doneRev)
    (d : Fin ONH.K) (hpd : ONH.forest.parent d = some X)
    (hearly : (ONH.childOrder X).idxOf d < pieceLoIdx ONH X head) :
    ProtectedBefore H ONH st d v := by
  have hhead : head ∈ doneRev.reverse ++ head :: rest := by simp
  have hbound : pieceLoIdx ONH X head ≤ pieceHiIdx ONH X head := by
    cases head with
    | reg c => exact le_refl _
    | unreg lo hi => exact (hpv.wf _ hhead).1
  have hordered := (List.pairwise_append.mp hpv.ordered).2.1
  have hheadrest := (List.pairwise_cons.mp hordered).1
  have hdone_piece : ∀ p, p ∈ doneRev.reverse ++ head :: rest →
      pieceLoIdx ONH X p ≤ (ONH.childOrder X).idxOf d → p ∈ doneRev := by
    intro p hm hlow
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_reverse.mp hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have hlt := hheadrest p hm
        omega
  intro y hp hy ht
  rcases hpv.cover d hpd with hret | hreg | ⟨lo, hi, hrun, hlow, hhigh⟩
  · exact hlife.retired_complete d hret y hp hy
  · exact hdone (.reg d) (hdone_piece _ hreg (le_refl _)) y hp hy ht
  · exact hdone (.unreg lo hi) (hdone_piece _ hrun hlow) y hp
      ⟨d, hpd, hlow, hhigh, hy⟩ ht

end SSSP.Evaluation
