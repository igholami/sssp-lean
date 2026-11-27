import SSSP.Local.StoredSupportWindows

/-! A shared grid and per-name narrow search windows from actual support arrays.
The caller must construct the named supports and establish their aspect bounds. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem support_mem (supports : Array (ℝ×ℝ)) (i : Fin supports.size) :
    supports[i.val]∈supports.toList := by
  simpa using (List.getElem_mem (l:=supports.toList) (by simpa using i.isLt))

structure StoredNamedSupportGrid (supports : Array (ℝ×ℝ)) (width : ℕ) where
  grid : DoublingGrid
  windows : ∀name : Fin supports.size,StoredSupportWindow grid supports[name.val] width

noncomputable def buildStoredNamedSupportGrid (supports : Array (ℝ×ℝ)) (width : ℕ)
    (hpos : ∀p∈supports.toList,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈supports.toList,p.2≤p.1*(2 : ℝ)^width) :
    Comp (StoredNamedSupportGrid supports width) := by
  let grid:=buildUniformWidthGrid width supports.toList hpos hw
  let windows:=buildDependentTable (fun name : Fin supports.size =>
    buildStoredSupportWindow grid.val.val supports[name.val] width
      (hpos _ (support_mem supports name)) (hw _ (support_mem supports name))
      (grid.val.property _ (support_mem supports name)))
  exact {val :=⟨grid.val.val,windows.val⟩,trace :=grid.trace++windows.trace}

theorem buildStoredNamedSupportGrid_cost (supports : Array (ℝ×ℝ)) (width : ℕ)
    (hpos : ∀p∈supports.toList,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈supports.toList,p.2≤p.1*(2 : ℝ)^width) :
    (buildStoredNamedSupportGrid supports width hpos hw).cost≤
      3*Nat.clog 2 (supports.size+2)*supports.size+
      (48+5*(width+1)+64*(Nat.clog 2 ((buildStoredNamedSupportGrid supports width hpos hw).val.grid.len+2)+1))*supports.size := by
  let grid:=buildUniformWidthGrid width supports.toList hpos hw
  let build:=fun name : Fin supports.size =>
    buildStoredSupportWindow grid.val.val supports[name.val] width
      (hpos _ (support_mem supports name)) (hw _ (support_mem supports name))
      (grid.val.property _ (support_mem supports name))
  let windows:=buildDependentTable build
  have hg:=buildUniformWidthGrid_cost width supports.toList hpos hw
  change grid.cost≤_ at hg
  simp only [Array.length_toList] at hg
  have hs : ((List.finRange supports.size).map (fun name =>(build name).cost)).sum≤
      ((List.finRange supports.size).map (fun _ =>36+64*(Nat.clog 2 (grid.val.val.len+2)+1))).sum := by
    apply List.sum_le_sum
    intro name hm
    exact buildStoredSupportWindow_cost _ _ _ _ _ _
  simp only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul] at hs
  have hc : windows.cost≤supports.size*(38+64*(Nat.clog 2 (grid.val.val.len+2)+1)) :=by
    change (buildDependentTable build).cost≤_
    rw [buildDependentTable_cost]
    nlinarith
  unfold buildStoredNamedSupportGrid
  simp only [Comp.cost,List.length_append]
  change grid.cost+windows.cost≤3*Nat.clog 2 (supports.size+2)*supports.size+
    (48+5*(width+1)+64*(Nat.clog 2 (grid.val.val.len+2)+1))*supports.size
  nlinarith

end SSSP.Local
