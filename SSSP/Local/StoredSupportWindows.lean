import SSSP.Local.GridWidthBounds
import SSSP.Local.GridClassification
import SSSP.Primitives.DependentTable

/-! Materialize two search sentinels per polynomial-width named support. Event
queries subsequently search only that support's consecutive grid positions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

theorem DoublingGrid.base_pow_step (grid : DoublingGrid) (i : Fin grid.len)
    (distance : ℕ) (hb : i.val+distance < grid.len) :
    (2 : ℝ)^distance*grid.base i ≤ grid.base ⟨i.val+distance,hb⟩ := by
  induction distance with
  | zero =>simp
  | succ d ih =>
    have hd : i.val+d < grid.len :=by omega
    have hp:=ih hd
    have hs:=grid.disjoint_step ⟨i.val+d,hd⟩ (by omega)
    rw [pow_succ]
    change (2 : ℝ)^d*2*grid.base i ≤ grid.base ⟨i.val+(d+1),hb⟩
    convert le_trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)) hs using 1  <;> ring

theorem grid_interval_class_span (grid : DoublingGrid) (width : ℕ) (lower upper : ℝ)
    (hw : upper ≤ lower*(2 : ℝ)^width)
    (i j : Fin grid.len) (hil : grid.base i ≤ lower) (hiu : lower < 2*grid.base i)
    (hjl : grid.base j ≤ upper) (hju : upper < 2*grid.base j) (hlu : lower ≤ upper) :
    i.val ≤ j.val ∧j.val-i.val ≤ width := by
  have hij:=grid.class_mono hil hiu hjl hju hlu
  refine ⟨hij,?_⟩
  by_contra hn
  have hpow : (2 : ℝ)^(width+1) ≤ (2 : ℝ)^(j.val-i.val) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum : i.val+(j.val-i.val)=j.val :=Nat.add_sub_of_le hij
  have hb : i.val+(j.val-i.val) < grid.len :=by rw [hsum];exact j.isLt
  have hstep:=grid.base_pow_step i (j.val-i.val) hb
  have he : (⟨i.val+(j.val-i.val),hb⟩ : Fin grid.len)=j :=Fin.ext hsum
  rw [he] at hstep
  have hp:=grid.base_pos i
  have hwpos : (0 : ℝ) < 2^width :=by positivity
  have hm:=mul_le_mul_of_nonneg_right hpow hp.le
  rw [pow_succ] at hm
  nlinarith

structure StoredSupportWindow (grid : DoublingGrid) (support : ℝ×ℝ) (width : ℕ) where
  lo : ℕ
  hi : ℕ
  span : hi-lo ≤ width
  coverage : ∀x : ℝ,support.1 ≤ x →x ≤ support.2 →∃i : Fin grid.len,
    grid.base i ≤ x ∧x < 2*grid.base i ∧lo ≤ i.val ∧i.val ≤ hi

noncomputable def buildStoredSupportWindow (grid : DoublingGrid) (support : ℝ×ℝ)
    (width : ℕ) (hpos : 0 < support.1 ∧support.1 ≤ support.2)
    (hw : support.2 ≤ support.1*(2 : ℝ)^width)
    (hcover : ∀x : ℝ,support.1 ≤ x →x ≤ support.2 →∃i : Fin grid.len,
      grid.base i ≤ x ∧x < 2*grid.base i) : Comp (StoredSupportWindow grid support width) := by
  let lower:=Comp.emit .arrayRead support.1
  let upper:=Comp.emit .arrayRead support.2
  let lo:=classifyStoredGrid grid 0 grid.len lower.val
  let hi:=classifyStoredGrid grid 0 grid.len upper.val
  let stored:=Comp.emitN .arrayWrite 2 (lo.val,hi.val)
  have hspec : hi.val-lo.val ≤ width ∧∀x : ℝ,support.1 ≤ x →x ≤ support.2 →∃i : Fin grid.len,
      grid.base i ≤ x ∧x < 2*grid.base i ∧lo.val ≤ i.val ∧i.val ≤ hi.val := by
    obtain ⟨i,hil,hiu⟩:=hcover support.1 le_rfl hpos.2
    obtain ⟨j,hjl,hju⟩:=hcover support.2 hpos.2 le_rfl
    have hlo : lo.val=i.val :=classifyStoredGrid_correct grid 0 grid.len support.1 i hil hiu (Nat.zero_le _) (Nat.le_of_lt i.isLt)
    have hhi : hi.val=j.val :=classifyStoredGrid_correct grid 0 grid.len support.2 j hjl hju (Nat.zero_le _) (Nat.le_of_lt j.isLt)
    refine ⟨by rw [hlo,hhi];exact (grid_interval_class_span grid width _ _ hw i j hil hiu hjl hju hpos.2).2,?_⟩
    intro x hxl hxu
    obtain ⟨k,hkl,hku⟩:=hcover x hxl hxu
    refine ⟨k,hkl,hku,?_,?_⟩
    · rw [hlo]
      exact grid.class_mono hil hiu hkl hku hxl
    · rw [hhi]
      exact grid.class_mono hkl hku hjl hju hxu
  exact {
    val := {lo:=stored.val.1,hi:=stored.val.2,span:=hspec.1,coverage:=hspec.2}
    trace :=lower.trace++upper.trace++lo.trace++hi.trace++stored.trace }

theorem buildStoredSupportWindow_cost (grid : DoublingGrid) (support : ℝ×ℝ)
    (width : ℕ) (hpos : 0 < support.1 ∧support.1 ≤ support.2)
    (hw : support.2 ≤ support.1*(2 : ℝ)^width)
    (hcover : ∀x : ℝ,support.1 ≤ x →x ≤ support.2 →∃i : Fin grid.len,
      grid.base i ≤ x ∧x < 2*grid.base i) :
    (buildStoredSupportWindow grid support width hpos hw hcover).cost ≤ 
      36+64*(Nat.clog 2 (grid.len+2)+1) := by
  have hl:=classifyStoredGrid_cost grid 0 grid.len support.1
  have hu:=classifyStoredGrid_cost grid 0 grid.len support.2
  simp only [Nat.sub_zero] at hl hu
  unfold buildStoredSupportWindow
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,
    List.length_nil,List.length_replicate]
  change 1+1+(classifyStoredGrid grid 0 grid.len support.1).cost+
    (classifyStoredGrid grid 0 grid.len support.2).cost+2 ≤ _
  omega

end SSSP.Local
