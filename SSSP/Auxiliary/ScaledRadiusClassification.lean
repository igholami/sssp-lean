import SSSP.Auxiliary.ScaledGridConstruction
import SSSP.Auxiliary.RadiusClassification

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

theorem radiusGridTest_scaled {shift len : ℕ} (table : Fin len → DyadicRegister shift)
    (radius : DyadicRegister shift) (offset i : ℕ) :
    (radiusGridTest len (fun j => (table j).stored) radius.stored offset i).val =
      (radiusGridTest len (fun j => (table j).denote) radius.denote offset i).val := by
  simp only [radiusGridTest,Comp.bind_val',Comp.emit_val]
  unfold radiusGridLookup
  split_ifs with h
  · simp only [Comp.bind_val',Comp.emit_val]
    apply decide_eq_decide.mpr
    exact (div_lt_div_iff_of_pos_right (DyadicRegister.scale_pos shift)).symm
  · rfl

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Proof view only; the classifier below reads `stored` entries instead. -/
noncomputable def ScaledPieceGrid.radiusSpecification (v : Fin (auxGraph D cert).n)
    (grid : ScaledPieceGrid D cert (graphPieceRep D cert v)) : RadiusGridTable D cert v where
  len := grid.entries.size
  size_eq := grid.size_eq
  entry := fun i => (grid.lookup i).denote
  correct := grid.lookup_denote

noncomputable def classifyScaledRadius (v : Fin (auxGraph D cert).n)
    (grid : ScaledPieceGrid D cert (graphPieceRep D cert v))
    (r R : DyadicRegister 7) (finger jump : ℕ) : Comp (ℕ × ℕ) :=
  Comp.bind (fingerSearch (radiusGridTest grid.entries.size (fun i => (grid.lookup i).stored) r.stored 6)
    finger (jump + 2) (grid.entries.size - 7)) fun q =>
      Comp.bind (fingerSearch (radiusGridTest grid.entries.size (fun i => (grid.lookup i).stored) R.stored 0)
        q (jump + 8) (grid.entries.size - 1)) fun u => Comp.pure (q,u)

theorem classifyScaledRadius_correct (u v : Fin (auxGraph D cert).n)
    (hu : u ≠ auxRoot D cert) (hv : v ≠ auxRoot D cert)
    (hsame : graphPieceRep D cert u = graphPieceRep D cert v)
    (hoverlap : rangesOverlap D cert u v)
    (grid : ScaledPieceGrid D cert (graphPieceRep D cert v))
    (r R : DyadicRegister 7) (hr : r.denote = auxr D cert v) (hR : R.denote = auxR D cert v)
    (finger jump : ℕ) (hf : finger = qIdx D cert u)
    (hj : jump = Nat.clog 2 (16 * D.h + 2)) :
    (classifyScaledRadius D cert v grid r R finger jump).val = (qIdx D cert v,uIdx D cert v) := by
  subst finger jump
  let table := grid.radiusSpecification D cert v
  have htq : ∀ i, (radiusGridTest grid.entries.size (fun j => (grid.lookup j).stored) r.stored 6 i).val =
      decide (qIdx D cert v ≤ i) := by
    intro i
    rw [radiusGridTest_scaled,hr]
    exact radiusGridTest_q D cert v hv table i
  have htu : ∀ i, (radiusGridTest grid.entries.size (fun j => (grid.lookup j).stored) R.stored 0 i).val =
      decide (uIdx D cert v ≤ i) := by
    intro i
    rw [radiusGridTest_scaled,hR]
    exact radiusGridTest_u D cert v hv table i
  have hjump := finger_jump_bounds D cert hu hv hsame hoverlap
  have hqu := qIdx_add_five_lt_uIdx D cert hv
  have hlen := uIdx_lt_gridLen D cert hv
  have hsize := grid.size_eq
  have hq := fingerSearch_correct
    (radiusGridTest grid.entries.size (fun i => (grid.lookup i).stored) r.stored 6)
    (qIdx D cert v) (qIdx D cert u) (Nat.clog 2 (16 * D.h + 2) + 2)
    (grid.entries.size - 7) htq hjump.2.1 hjump.1 (by omega)
  simp only [classifyScaledRadius,Comp.bind_val',Comp.pure_val,hq]
  have hup := fingerSearch_correct
    (radiusGridTest grid.entries.size (fun i => (grid.lookup i).stored) R.stored 0)
    (uIdx D cert v) (qIdx D cert v) (Nat.clog 2 (16 * D.h + 2) + 8)
    (grid.entries.size - 1) htu (by omega) hjump.2.2 (by omega)
  rw [hup]

theorem classifyScaledRadius_cost (v : Fin (auxGraph D cert).n)
    (grid : ScaledPieceGrid D cert (graphPieceRep D cert v))
    (r R : DyadicRegister 7) (finger jump : ℕ) :
    (classifyScaledRadius D cert v grid r R finger jump).cost ≤
      40 + 23 * (Nat.clog 2 (2 * (jump + 2) + 2) + 1) +
        23 * (Nat.clog 2 (2 * (jump + 8) + 2) + 1) := by
  have hq := fingerSearch_cost
    (radiusGridTest grid.entries.size (fun i => (grid.lookup i).stored) r.stored 6)
    4 finger (jump + 2) (grid.entries.size - 7) (radiusGridTest_cost _ _ _ _)
  have hu := fingerSearch_cost
    (radiusGridTest grid.entries.size (fun i => (grid.lookup i).stored) R.stored 0)
    4 ((fingerSearch (radiusGridTest grid.entries.size (fun i => (grid.lookup i).stored) r.stored 6)
      finger (jump + 2) (grid.entries.size - 7)).val) (jump + 8) (grid.entries.size - 1)
    (radiusGridTest_cost _ _ _ _)
  simp only [classifyScaledRadius,Comp.bind_cost',Comp.pure_cost]
  omega

end SSSP.Auxiliary
