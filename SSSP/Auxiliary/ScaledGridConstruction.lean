import SSSP.Primitives.ScaledRegisters
import SSSP.Auxiliary.OctaveSpans

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives

noncomputable def growScaledGrid {shift : ℕ} : ℕ → DyadicRegister shift →
    DyadicRegister shift → Array (DyadicRegister shift) → Comp (Array (DyadicRegister shift))
  | 0, _, _, entries => Comp.pure entries
  | fuel + 1, current, top, entries =>
      Comp.bind (DyadicRegister.le current top) fun due =>
        Comp.bind (Comp.emit .branch due) fun take =>
          if take then
            Comp.bind (Comp.emit .arrayWrite (entries.push current)) fun next =>
              Comp.bind (DyadicRegister.double current) fun doubled =>
                growScaledGrid fuel doubled top next
          else Comp.pure entries

theorem growScaledGrid_cost {shift : ℕ} (fuel : ℕ) (current top : DyadicRegister shift)
    (entries : Array (DyadicRegister shift)) :
    (growScaledGrid fuel current top entries).cost ≤ 4 * fuel := by
  induction fuel generalizing current entries with
  | zero => simp [growScaledGrid]
  | succ fuel ih =>
    simp only [growScaledGrid,Comp.bind_cost',DyadicRegister.le_cost,Comp.emit_cost,Comp.emit_val]
    cases h : (DyadicRegister.le current top).val <;>
      simp only [h,Bool.false_eq_true,↓reduceIte,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        DyadicRegister.double_cost,Comp.pure_cost]
    · omega
    · have hh := ih (DyadicRegister.double current).val (entries.push current)
      omega

private theorem grid_le_backing {shift : ℕ} (a b : DyadicRegister shift) :
    (DyadicRegister.le a b).val = true ↔ a.stored ≤ b.stored := by
  unfold DyadicRegister.le Comp.realLe
  simp only [Comp.emit_val,decide_eq_true_eq]

theorem growScaledGrid_spec {shift : ℕ} (count fuel : ℕ)
    (current top : DyadicRegister shift) (entries : Array (DyadicRegister shift))
    (hcount : count < fuel)
    (hinside : ∀ i < count, (2 : ℝ) ^ i * current.stored ≤ top.stored)
    (houtside : top.stored < (2 : ℝ) ^ count * current.stored) :
    (growScaledGrid fuel current top entries).val.toList = entries.toList ++
      List.ofFn (fun i : Fin count => (⟨(2 : ℝ) ^ i.val * current.stored⟩ : DyadicRegister shift)) := by
  induction count generalizing fuel current entries with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hnot : (DyadicRegister.le current top).val = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        have hle := (grid_le_backing current top).mp ht
        simp only [pow_zero,one_mul] at houtside
        linarith
      simp [growScaledGrid,hnot]
  | succ count ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hdue : (DyadicRegister.le current top).val = true := by
        apply (grid_le_backing current top).mpr
        simpa using hinside 0 (by omega)
      have hdbl : (DyadicRegister.double current).val.stored = current.stored + current.stored := rfl
      have hin : ∀ i < count, (2 : ℝ) ^ i * (DyadicRegister.double current).val.stored ≤ top.stored := by
        intro i hi
        have hh := hinside (i + 1) (by omega)
        rw [hdbl]
        convert hh using 1 <;> ring
      have hout : top.stored < (2 : ℝ) ^ count * (DyadicRegister.double current).val.stored := by
        rw [hdbl]
        convert houtside using 1 <;> ring
      simp only [growScaledGrid,Comp.bind_val',Comp.emit_val,hdue,↓reduceIte]
      rw [ih fuel (DyadicRegister.double current).val (entries.push current) (by omega) hin hout]
      rw [Array.toList_push,List.ofFn_succ]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
      rw [List.append_assoc,List.singleton_append]
      congr 2
      apply congrArg (fun f : Fin count → DyadicRegister shift => List.ofFn f)
      funext i
      congr 1
      rw [hdbl]
      ring

theorem growScaledGrid_output_cost {shift : ℕ} (fuel : ℕ)
    (current top : DyadicRegister shift) (entries : Array (DyadicRegister shift)) :
    entries.size ≤ (growScaledGrid fuel current top entries).val.size ∧
      (growScaledGrid fuel current top entries).cost ≤
        4 * ((growScaledGrid fuel current top entries).val.size - entries.size) + 2 := by
  induction fuel generalizing current entries with
  | zero => simp [growScaledGrid]
  | succ fuel ih =>
    simp only [growScaledGrid,Comp.bind_val',Comp.bind_cost',DyadicRegister.le_cost,Comp.emit_cost,Comp.emit_val]
    cases h : (DyadicRegister.le current top).val with
    | false => simp [h,Comp.pure_val,Comp.pure_cost]
    | true =>
      simp only [h,↓reduceIte,Comp.bind_val',Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        DyadicRegister.double_cost]
      have hi := ih (DyadicRegister.double current).val (entries.push current)
      simp only [Array.size_push] at hi
      constructor <;> omega

open SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

structure ScaledPieceGrid (c : Fin (auxGraph D cert).n) where
  entries : Array (DyadicRegister 7)
  entries_spec : entries.toList = List.ofFn
    (fun i : Fin (gridLen D cert c) => (⟨(2 : ℝ) ^ i.val * pieceMinR D cert c⟩ : DyadicRegister 7))

noncomputable def buildScaledPieceGrid (c : Fin (auxGraph D cert).n)
    (hc : c ≠ auxRoot D cert) (minimum maximum : ℝ) (size : ℕ)
    (hmin : minimum = pieceMinR D cert c) (hmax : maximum = pieceMaxR D cert c)
    (hsize : (graphPieceOf D cert c).card = size) : Comp (ScaledPieceGrid D cert c) := by
  let origin := DyadicRegister.copyBacking 7 minimum
  let top := Comp.doubleReal 11 maximum
  let initial := Comp.emit .arrayWrite (#[] : Array (DyadicRegister 7))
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
  have hlength : gridLen D cert c = m + 12 := rfl
  have hin : ∀ i < gridLen D cert c, (2 : ℝ) ^ i * origin.val.stored ≤ (⟨top.val⟩ : DyadicRegister 7).stored := by
    intro i hi
    change (2 : ℝ) ^ i * minimum ≤ (Comp.doubleReal 11 maximum).val
    rw [hmin,hmax,Comp.doubleReal_val]
    have hip : i ≤ m + 11 := by omega
    calc
      _ ≤ (2 : ℝ) ^ (m + 11) * pieceMinR D cert c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hip) hminpos.le
      _ = ((2 : ℝ) ^ m * pieceMinR D cert c) * 2048 := by rw [pow_add]; norm_num; ring
      _ ≤ pieceMaxR D cert c * 2048 := mul_le_mul_of_nonneg_right hlow (by norm_num)
      _ = _ := by norm_num; ring
  have hout : (⟨top.val⟩ : DyadicRegister 7).stored <
      (2 : ℝ) ^ gridLen D cert c * origin.val.stored := by
    change (Comp.doubleReal 11 maximum).val < (2 : ℝ) ^ gridLen D cert c * minimum
    rw [hmin,hmax,Comp.doubleReal_val,hlength]
    have hh := mul_lt_mul_of_pos_right hhigh (by norm_num : (0 : ℝ) < 2048)
    convert hh using 1 <;> norm_num [pow_add,pow_succ] <;> ring
  have hcap := gridLen_le D cert hc
  rw [hsize] at hcap
  have hs := growScaledGrid_spec (gridLen D cert c) (21 * size + 1)
    origin.val ⟨top.val⟩ initial.val (by omega) hin hout
  have hspec : run.val.toList = List.ofFn (fun i : Fin (gridLen D cert c) =>
      (⟨(2 : ℝ) ^ i.val * pieceMinR D cert c⟩ : DyadicRegister 7)) := by
    simpa only [run,initial,Comp.emit_val,Array.toList_empty,List.nil_append,origin,
      DyadicRegister.copyBacking,Comp.bind_val',Comp.emit_val,Comp.pure_val,hmin] using hs
  exact { val := ⟨run.val,hspec⟩
          trace := origin.trace ++ top.trace ++ initial.trace ++ run.trace }

theorem buildScaledPieceGrid_cost (c : Fin (auxGraph D cert).n)
    (hc : c ≠ auxRoot D cert) (minimum maximum : ℝ) (size : ℕ)
    (hmin : minimum = pieceMinR D cert c) (hmax : maximum = pieceMaxR D cert c)
    (hsize : (graphPieceOf D cert c).card = size) :
    (buildScaledPieceGrid D cert c hc minimum maximum size hmin hmax hsize).cost ≤ 84 * size + 63 := by
  have h := growScaledGrid_cost (21 * size + 1) (DyadicRegister.copyBacking 7 minimum).val
    (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 7) (#[] : Array (DyadicRegister 7))
  change ((DyadicRegister.copyBacking 7 minimum).trace ++ (Comp.doubleReal 11 maximum).trace ++
    [Op.arrayWrite] ++ (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 7 minimum).val
      (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 7) (#[] : Array (DyadicRegister 7))).trace).length ≤ _
  simp only [List.length_append,List.length_singleton]
  change (DyadicRegister.copyBacking 7 minimum).cost + (Comp.doubleReal 11 maximum).cost + 1 +
    (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 7 minimum).val
      (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 7) (#[] : Array (DyadicRegister 7))).cost ≤ _
  rw [DyadicRegister.copyBacking_cost,Comp.doubleReal_cost]
  omega

namespace ScaledPieceGrid

variable {D cert} {c : Fin (auxGraph D cert).n}

theorem size_eq (grid : ScaledPieceGrid D cert c) : grid.entries.size = gridLen D cert c := by
  have h := congrArg List.length grid.entries_spec
  simpa only [Array.length_toList,List.length_ofFn] using h

noncomputable def lookup (grid : ScaledPieceGrid D cert c) (i : Fin grid.entries.size) : DyadicRegister 7 :=
  grid.entries[i.val]

theorem lookup_denote (grid : ScaledPieceGrid D cert c) (i : Fin grid.entries.size) :
    (grid.lookup i).denote = gridVal D cert c i.val := by
  have he : grid.entries[i.val] = (⟨(2 : ℝ) ^ i.val * pieceMinR D cert c⟩ : DyadicRegister 7) := by
    have hi : i.val < gridLen D cert c := by rw [← grid.size_eq]; exact i.isLt
    have ho := congrArg (fun xs : List (DyadicRegister 7) => xs[i.val]?) grid.entries_spec
    rw [Array.getElem?_toList,Array.getElem?_eq_getElem i.isLt,List.getElem?_ofFn,dif_pos hi] at ho
    exact Option.some.inj ho
  unfold lookup
  rw [he]
  unfold DyadicRegister.denote gridVal gridOrigin
  norm_num
  ring

end ScaledPieceGrid

noncomputable def buildScaledPieceGridWithCapacity (c : Fin (auxGraph D cert).n)
    (hc : c ≠ auxRoot D cert) (minimum maximum : ℝ) (size : ℕ)
    (hmin : minimum = pieceMinR D cert c) (hmax : maximum = pieceMaxR D cert c)
    (hsize : (graphPieceOf D cert c).card ≤ size) : Comp (ScaledPieceGrid D cert c) := by
  let origin := DyadicRegister.copyBacking 7 minimum
  let top := Comp.doubleReal 11 maximum
  let initial := Comp.emit .arrayWrite (#[] : Array (DyadicRegister 7))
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
  have hlength : gridLen D cert c = m + 12 := rfl
  have hin : ∀ i < gridLen D cert c, (2 : ℝ) ^ i * origin.val.stored ≤ (⟨top.val⟩ : DyadicRegister 7).stored := by
    intro i hi
    change (2 : ℝ) ^ i * minimum ≤ (Comp.doubleReal 11 maximum).val
    rw [hmin,hmax,Comp.doubleReal_val]
    have hip : i ≤ m + 11 := by omega
    calc
      _ ≤ (2 : ℝ) ^ (m + 11) * pieceMinR D cert c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hip) hminpos.le
      _ = ((2 : ℝ) ^ m * pieceMinR D cert c) * 2048 := by rw [pow_add]; norm_num; ring
      _ ≤ pieceMaxR D cert c * 2048 := mul_le_mul_of_nonneg_right hlow (by norm_num)
      _ = _ := by norm_num; ring
  have hout : (⟨top.val⟩ : DyadicRegister 7).stored <
      (2 : ℝ) ^ gridLen D cert c * origin.val.stored := by
    change (Comp.doubleReal 11 maximum).val < (2 : ℝ) ^ gridLen D cert c * minimum
    rw [hmin,hmax,Comp.doubleReal_val,hlength]
    have hh := mul_lt_mul_of_pos_right hhigh (by norm_num : (0 : ℝ) < 2048)
    convert hh using 1 <;> norm_num [pow_add,pow_succ] <;> ring
  have hcap := gridLen_le D cert hc
  have hcapBound : gridLen D cert c ≤ 21 * size := by omega

  have hs := growScaledGrid_spec (gridLen D cert c) (21 * size + 1)
    origin.val ⟨top.val⟩ initial.val (by omega) hin hout
  have hspec : run.val.toList = List.ofFn (fun i : Fin (gridLen D cert c) =>
      (⟨(2 : ℝ) ^ i.val * pieceMinR D cert c⟩ : DyadicRegister 7)) := by
    simpa only [run,initial,Comp.emit_val,Array.toList_empty,List.nil_append,origin,
      DyadicRegister.copyBacking,Comp.bind_val',Comp.emit_val,Comp.pure_val,hmin] using hs
  exact { val := ⟨run.val,hspec⟩
          trace := origin.trace ++ top.trace ++ initial.trace ++ run.trace }

theorem buildScaledPieceGridWithCapacity_cost (c : Fin (auxGraph D cert).n)
    (hc : c ≠ auxRoot D cert) (minimum maximum : ℝ) (size : ℕ)
    (hmin : minimum = pieceMinR D cert c) (hmax : maximum = pieceMaxR D cert c)
    (hsize : (graphPieceOf D cert c).card ≤ size) :
    (buildScaledPieceGridWithCapacity D cert c hc minimum maximum size hmin hmax hsize).cost ≤
      84 * (graphPieceOf D cert c).card + 61 := by
  have h := (growScaledGrid_output_cost (21 * size + 1) (DyadicRegister.copyBacking 7 minimum).val
    (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 7) (#[] : Array (DyadicRegister 7))).2
  have hlen : (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 7 minimum).val
    (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 7) (#[] : Array (DyadicRegister 7))).val.size =
      gridLen D cert c :=
    (buildScaledPieceGridWithCapacity D cert c hc minimum maximum size hmin hmax hsize).val.size_eq
  simp only [Array.size_empty,Nat.sub_zero] at h
  rw [hlen] at h
  have hgrid := gridLen_le D cert hc
  change ((DyadicRegister.copyBacking 7 minimum).trace ++ (Comp.doubleReal 11 maximum).trace ++
    [Op.arrayWrite] ++ (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 7 minimum).val
      (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 7) (#[] : Array (DyadicRegister 7))).trace).length ≤ _
  simp only [List.length_append,List.length_singleton]
  change (DyadicRegister.copyBacking 7 minimum).cost + (Comp.doubleReal 11 maximum).cost + 1 +
    (growScaledGrid (21 * size + 1) (DyadicRegister.copyBacking 7 minimum).val
      (⟨(Comp.doubleReal 11 maximum).val⟩ : DyadicRegister 7) (#[] : Array (DyadicRegister 7))).cost ≤ _
  rw [DyadicRegister.copyBacking_cost,Comp.doubleReal_cost]
  omega

end SSSP.Auxiliary
