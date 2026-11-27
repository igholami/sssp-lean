import SSSP.Auxiliary.AuxiliaryComponentConstruction
import SSSP.Primitives.ComponentRangeSummary

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

structure CompanionPieceRangeData
    (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert)) where
  entries : Fin (auxGraph D cert).n → Option (ComponentRangeEntry (auxGraph D cert).n)
  correct : ∀ c, C.components.representative c = c →
    ∃ entry, entries c = some entry ∧ entry.seed ∈ graphPieceOf D cert c ∧
      128 * entry.lower = pieceMinR D cert c ∧ 128 * entry.upper = pieceMaxR D cert c
  seed_spec : ∀ c entry, entries c = some entry → 128 * entry.lower = auxr D cert entry.seed

noncomputable def buildCompanionPieceRanges
    (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))
    (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, 128 * lower v = auxr D cert v) (hu : ∀ v, 128 * upper v = auxR D cert v) :
    Comp (CompanionPieceRangeData D cert C) := by
  let run := buildComponentRanges C.components.representative lower upper (List.finRange (auxGraph D cert).n)
  have hcorrect : ∀ c, C.components.representative c = c →
      ∃ entry, run.val c = some entry ∧ entry.seed ∈ graphPieceOf D cert c ∧
        128 * entry.lower = pieceMinR D cert c ∧ 128 * entry.upper = pieceMaxR D cert c := by
    intro c hc
    have hfixed : graphPieceRep D cert c = c := (congrFun C.representative_spec c).symm.trans hc
    have hmem : ∀ v, C.components.representative v = c ↔ v ∈ graphPieceOf D cert c := by
      intro v
      rw [C.representative_spec,← graphPieceRep_eq_iff D cert c v,hfixed]
      exact eq_comm
    have hs := buildComponentRanges_correct C.components.representative lower upper
      (List.finRange (auxGraph D cert).n) c
    change ComponentRangeSpec _ _ _ _ _ (run.val c) at hs
    cases he : run.val c with
    | none =>
      rw [he] at hs
      exact False.elim (hs c (List.mem_finRange c) hc)
    | some entry =>
      rw [he] at hs
      obtain ⟨hseed,hkey,hvalue,hmin,hmax,u,humem,hukey,huvalue⟩ := hs
      have hseedmem := (hmem entry.seed).mp hkey
      have humem' := (hmem u).mp hukey
      refine ⟨entry,rfl,hseedmem,?_,?_⟩
      · apply le_antisymm
        · apply Finset.le_inf'
          intro v hv
          calc
           128*entry.lower≤128*lower v := mul_le_mul_of_nonneg_left
             (hmin v (List.mem_finRange v) ((hmem v).mpr hv)) (by norm_num)
           _=auxr D cert v := hl v
        · rw [hvalue,hl]
          exact pieceMinR_le D cert hseedmem
      · apply le_antisymm
        · rw [huvalue,hu]
          exact le_pieceMaxR D cert humem'
        · apply Finset.sup'_le
          intro v hv
          rw [← hu v]
          exact mul_le_mul_of_nonneg_left
            (hmax v (List.mem_finRange v) ((hmem v).mpr hv)) (by norm_num)
  have hseed : ∀ c entry, run.val c = some entry → 128 * entry.lower = auxr D cert entry.seed := by
    intro c entry he
    have hs := buildComponentRanges_correct C.components.representative lower upper
      (List.finRange (auxGraph D cert).n) c
    change ComponentRangeSpec _ _ _ _ _ (run.val c) at hs
    rw [he] at hs
    exact (congrArg (fun x : ℝ=>128*x) hs.2.2.1).trans (hl entry.seed)
  exact { val := ⟨run.val,hcorrect,hseed⟩
          trace := run.trace }

theorem buildCompanionPieceRanges_cost
    (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))
    (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, 128 * lower v = auxr D cert v) (hu : ∀ v, 128 * upper v = auxR D cert v) :
    (buildCompanionPieceRanges D cert C lower upper hl hu).cost ≤ 15 * (auxGraph D cert).n := by
  have h := buildComponentRanges_cost C.components.representative lower upper (List.finRange (auxGraph D cert).n)
  simp only [List.length_finRange] at h
  exact h.trans (by omega)

end SSSP.Auxiliary
