import SSSP.Auxiliary.ScaledGridConstruction
import SSSP.Auxiliary.RadiusClassification
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- Ordinary physical-unit grid built from companion radii before entry scaling. -/
structure PhysicalPieceGrid (c : Fin (auxGraph D cert).n) where
 entries : Array (DyadicRegister 0)
 correct : entries.toList=List.ofFn (fun i : Fin (gridLen D cert c)=>
   (⟨gridVal D cert c i.val⟩ : DyadicRegister 0))

noncomputable def buildPhysicalPieceGrid (c : Fin (auxGraph D cert).n)
    (hc : c ≠ auxRoot D cert) (minimum maximum : ℝ) (size : ℕ)
    (hmin : 128 * minimum = pieceMinR D cert c) (hmax : 128 * maximum = pieceMaxR D cert c)
    (hsize : (graphPieceOf D cert c).card ≤ size) : Comp (PhysicalPieceGrid D cert c) := by
  let origin := DyadicRegister.copyBacking 0 minimum
  let top := Comp.doubleReal 11 maximum
  let initial := Comp.emit .arrayWrite (#[] : Array (DyadicRegister 0))
  let run := growScaledGrid (21 * size + 1) origin.val ⟨top.val⟩ initial.val
  have hminpos := pieceMinR_pos D cert hc
  let ratio := pieceMaxR D cert c / pieceMinR D cert c
  have hratio1 : 1 ≤ ratio := (one_le_div hminpos).mpr (pieceMinR_le_pieceMaxR D cert c)
  have hratiopos : 0 < ratio := by linarith
  let m := Nat.floor (Real.logb 2 ratio)
  have hlog : 0 ≤ Real.logb 2 ratio := Real.logb_nonneg (by norm_num) hratio1
  have hlow : (2 : ℝ) ^ m * pieceMinR D cert c ≤ pieceMaxR D cert c := by
    have hh := pow_two_le_of_le_logb hratiopos (Nat.floor_le hlog)
    exact (le_div_iff₀ hminpos).mp hh
  have hhigh : pieceMaxR D cert c < (2 : ℝ) ^ (m + 1) * pieceMinR D cert c := by
    have hh : ratio < (2 : ℝ) ^ (m + 1) := by
      apply lt_pow_two_of_logb_lt hratiopos
      simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 ratio)
    exact (div_lt_iff₀ hminpos).mp hh
  have hlowRaw : (2 : ℝ)^m*minimum≤maximum := by
    rw [← hmin,← hmax] at hlow
    nlinarith [hlow]
  have hhighRaw : maximum<(2 : ℝ)^(m+1)*minimum := by
    rw [← hmin,← hmax] at hhigh
    nlinarith [hhigh]
  have hlength : gridLen D cert c = m + 12 := rfl
  have hin : ∀ i < gridLen D cert c, (2 : ℝ) ^ i * origin.val.stored ≤ (⟨top.val⟩ : DyadicRegister 0).stored := by
    intro i hi
    change (2 : ℝ) ^ i * minimum ≤ (Comp.doubleReal 11 maximum).val
    rw [Comp.doubleReal_val]
    have hip : i ≤ m + 11 := by omega
    calc
      _ ≤ (2 : ℝ) ^ (m + 11) * minimum :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hip) (by nlinarith [hminpos])
      _ = ((2 : ℝ) ^ m * minimum) * 2048 := by rw [pow_add]; norm_num; ring
      _ ≤ maximum * 2048 := mul_le_mul_of_nonneg_right hlowRaw (by norm_num)
      _ = _ := by norm_num; ring
  have hout : (⟨top.val⟩ : DyadicRegister 0).stored <
      (2 : ℝ) ^ gridLen D cert c * origin.val.stored := by
    change (Comp.doubleReal 11 maximum).val < (2 : ℝ) ^ gridLen D cert c * minimum
    rw [Comp.doubleReal_val,hlength]
    have hh := mul_lt_mul_of_pos_right hhighRaw (by norm_num : (0 : ℝ) < 2048)
    convert hh using 1 <;> norm_num [pow_add,pow_succ] <;> ring
  have hcap := gridLen_le D cert hc
  have hcapBound : gridLen D cert c ≤ 21 * size := by omega

  have hs := growScaledGrid_spec (gridLen D cert c) (21 * size + 1)
    origin.val ⟨top.val⟩ initial.val (by omega) hin hout
  have hspec : run.val.toList = List.ofFn (fun i : Fin (gridLen D cert c) =>
      (⟨gridVal D cert c i.val⟩ : DyadicRegister 0)) := by
    have hminimum : minimum=gridOrigin D cert c := by
      unfold gridOrigin
      rw [← hmin]
      ring
    simpa only [run,initial,Comp.emit_val,Array.toList_empty,List.nil_append,origin,
      DyadicRegister.copyBacking,Comp.bind_val',Comp.emit_val,Comp.pure_val,hminimum,gridVal] using hs
  exact { val := ⟨run.val,hspec⟩
          trace := origin.trace ++ top.trace ++ initial.trace ++ run.trace }


namespace PhysicalPieceGrid
variable {D cert} {c : Fin (auxGraph D cert).n}
theorem size_eq (grid : PhysicalPieceGrid D cert c) : grid.entries.size=gridLen D cert c := by
 have h := congrArg List.length grid.correct
 simpa only [Array.length_toList,List.length_ofFn] using h
noncomputable def lookup (grid : PhysicalPieceGrid D cert c) (i : Fin grid.entries.size) : ℝ :=
 (grid.entries[i.val]).stored

theorem lookup_eq (grid : PhysicalPieceGrid D cert c) (i : Fin grid.entries.size) :
 grid.lookup i=gridVal D cert c i.val := by
 have hi : i.val<gridLen D cert c := by rw [← grid.size_eq]; exact i.isLt
 have h := congrArg (fun xs : List (DyadicRegister 0)=>xs[i.val]?) grid.correct
 rw [Array.getElem?_toList,Array.getElem?_eq_getElem i.isLt,List.getElem?_ofFn,dif_pos hi] at h
 exact congrArg DyadicRegister.stored (Option.some.inj h)

noncomputable def radiusTable (v : Fin (auxGraph D cert).n)
 (grid : PhysicalPieceGrid D cert (graphPieceRep D cert v)) : RadiusGridTable D cert v where
 len := grid.entries.size
 size_eq := grid.size_eq
 entry := grid.lookup
 correct := grid.lookup_eq
end PhysicalPieceGrid

theorem buildPhysicalPieceGrid_cost (c : Fin (auxGraph D cert).n)
    (hc : c ≠ auxRoot D cert) (minimum maximum : ℝ) (size : ℕ)
    (hmin : 128 * minimum = pieceMinR D cert c) (hmax : 128 * maximum = pieceMaxR D cert c)
    (hsize : (graphPieceOf D cert c).card ≤ size) :
    (buildPhysicalPieceGrid D cert c hc minimum maximum size hmin hmax hsize).cost ≤
      84 * (graphPieceOf D cert c).card + 61 := by
  have h := (growScaledGrid_output_cost (21 * size + 1) (DyadicRegister.copyBacking 0 minimum).val
    (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 0) (#[] : Array (DyadicRegister 0))).2
  have hlen : (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 0 minimum).val
    (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 0) (#[] : Array (DyadicRegister 0))).val.size =
      gridLen D cert c :=
    (buildPhysicalPieceGrid D cert c hc minimum maximum size hmin hmax hsize).val.size_eq
  simp only [Array.size_empty,Nat.sub_zero] at h
  rw [hlen] at h
  have hgrid := gridLen_le D cert hc
  change ((DyadicRegister.copyBacking 0 minimum).trace ++ (Comp.doubleReal 11 maximum).trace ++
    [Op.arrayWrite] ++ (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 0 minimum).val
      (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 0) (#[] : Array (DyadicRegister 0))).trace).length ≤ _
  simp only [List.length_append,List.length_singleton]
  change (DyadicRegister.copyBacking 0 minimum).cost + (Comp.doubleReal 11 maximum).cost + 1 +
    (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 0 minimum).val
      (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 0) (#[] : Array (DyadicRegister 0))).cost ≤ _
  rw [DyadicRegister.copyBacking_cost,Comp.doubleReal_cost]
  omega

end SSSP.Auxiliary
