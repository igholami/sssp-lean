import SSSP.Local.StoredSupportWindows
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

/-- An actual stored support window with its already-computed lower class.
Coverage extends down to that class base, as required by significant weights. -/
structure StoredSupportFrame (grid : DoublingGrid) (support : ℝ×ℝ) (width : ℕ) where
  window : StoredSupportWindow grid support width
  lower_valid : window.lo<grid.len
  lower_bounds : grid.base ⟨window.lo,lower_valid⟩≤support.1 ∧ support.1<2*grid.base ⟨window.lo,lower_valid⟩
  extended_coverage : ∀x : ℝ,grid.base ⟨window.lo,lower_valid⟩≤x→x≤support.2→∃i : Fin grid.len,
    grid.base i≤x ∧ x<2*grid.base i ∧ window.lo≤ i.val ∧ i.val≤window.hi

noncomputable def buildStoredSupportFrame (grid : DoublingGrid) (support : ℝ×ℝ)
    (width : ℕ) (hpos : 0<support.1 ∧ support.1≤support.2)
    (hw : support.2≤support.1*(2:ℝ)^width)
    (hcover : ∀x : ℝ,support.1≤x→x≤support.2→∃i : Fin grid.len,grid.base i≤x ∧ x<2*grid.base i) :
    Comp (StoredSupportFrame grid support width) := by
  let run:=buildStoredSupportWindow grid support width hpos hw hcover
  have hvalid : run.val.lo<grid.len := by
    obtain ⟨i,hil,hiu⟩:=hcover support.1 le_rfl hpos.2
    have hlo : run.val.lo=i.val := by
      change (classifyStoredGrid grid 0 grid.len support.1).val=i.val
      exact classifyStoredGrid_correct grid 0 grid.len support.1 i hil hiu (Nat.zero_le _) (Nat.le_of_lt i.isLt)
    rw [hlo]
    exact i.isLt
  have hbounds : grid.base ⟨run.val.lo,hvalid⟩≤support.1 ∧support.1<2*grid.base ⟨run.val.lo,hvalid⟩ := by
    obtain ⟨i,hil,hiu⟩:=hcover support.1 le_rfl hpos.2
    have hlo : run.val.lo=i.val := by
      change (classifyStoredGrid grid 0 grid.len support.1).val=i.val
      exact classifyStoredGrid_correct grid 0 grid.len support.1 i hil hiu (Nat.zero_le _) (Nat.le_of_lt i.isLt)
    have hindex : (⟨run.val.lo,hvalid⟩ : Fin grid.len)=i:=Fin.ext hlo
    rw [hindex]
    exact ⟨hil,hiu⟩
  have hspan : run.val.lo≤run.val.hi := by
    obtain ⟨j,_,_,hl,hu⟩:=run.val.coverage support.1 le_rfl hpos.2
    exact hl.trans hu
  have hext : ∀x : ℝ,grid.base ⟨run.val.lo,hvalid⟩≤x→x≤support.2→∃j : Fin grid.len,
      grid.base j≤x ∧x<2*grid.base j ∧run.val.lo≤ j.val ∧j.val≤run.val.hi := by
    intro x hx hu
    by_cases hl:support.1≤x
    · exact run.val.coverage x hl hu
    · refine ⟨⟨run.val.lo,hvalid⟩,hx,?_,le_rfl,hspan⟩
      exact (lt_of_not_ge hl).trans hbounds.2
  exact {val:=⟨run.val,hvalid,hbounds,hext⟩,trace:=run.trace}

@[simp] theorem buildStoredSupportFrame_window (grid : DoublingGrid) (support : ℝ×ℝ)
    (width : ℕ) (hpos : 0<support.1 ∧ support.1≤support.2)
    (hw : support.2≤support.1*(2:ℝ)^width)
    (hcover : ∀x : ℝ,support.1≤x→x≤support.2→∃i : Fin grid.len,grid.base i≤x ∧ x<2*grid.base i) :
    (buildStoredSupportFrame grid support width hpos hw hcover).val.window=
      (buildStoredSupportWindow grid support width hpos hw hcover).val := rfl

@[simp] theorem buildStoredSupportFrame_cost_eq (grid : DoublingGrid) (support : ℝ×ℝ)
    (width : ℕ) (hpos : 0<support.1 ∧ support.1≤support.2)
    (hw : support.2≤support.1*(2:ℝ)^width)
    (hcover : ∀x : ℝ,support.1≤x→x≤support.2→∃i : Fin grid.len,grid.base i≤x ∧ x<2*grid.base i) :
    (buildStoredSupportFrame grid support width hpos hw hcover).cost=
      (buildStoredSupportWindow grid support width hpos hw hcover).cost := rfl

theorem buildStoredSupportFrame_cost (grid : DoublingGrid) (support : ℝ×ℝ)
    (width : ℕ) (hpos : 0<support.1 ∧ support.1≤support.2)
    (hw : support.2≤support.1*(2:ℝ)^width)
    (hcover : ∀x : ℝ,support.1≤x→x≤support.2→∃i : Fin grid.len,grid.base i≤x ∧ x<2*grid.base i) :
    (buildStoredSupportFrame grid support width hpos hw hcover).cost≤36+64*(Nat.clog 2 (grid.len+2)+1) :=
  buildStoredSupportWindow_cost grid support width hpos hw hcover
end SSSP.Local
