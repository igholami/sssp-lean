import SSSP.Local.StoredSupportFrame
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem frameSupport_mem (supports : Array (ℝ×ℝ)) (i : Fin supports.size) :
    supports[i.val]∈supports.toList := by
  simpa using (List.getElem_mem (l:=supports.toList) (by simpa using i.isLt))

structure StoredNamedSupportFrameGrid (supports : Array (ℝ×ℝ)) (width : ℕ) where
  grid : DoublingGrid
  frames : ∀name : Fin supports.size,StoredSupportFrame grid supports[name.val] width

/-- Build the actual shared grid once and retain strong frames in the actual
dependent cache, with no separate semantic endpoint array. -/
noncomputable def buildStoredNamedSupportFrameGrid (supports : Array (ℝ×ℝ)) (width : ℕ)
    (hpos : ∀p∈supports.toList,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈supports.toList,p.2≤p.1*(2:ℝ)^width) :
    Comp (StoredNamedSupportFrameGrid supports width) := by
  let grid:=buildUniformWidthGrid width supports.toList hpos hw
  let frames:=buildDependentTable (fun name : Fin supports.size=>
    buildStoredSupportFrame grid.val.val supports[name.val] width
      (hpos _ (frameSupport_mem supports name)) (hw _ (frameSupport_mem supports name))
      (grid.val.property _ (frameSupport_mem supports name)))
  exact {val:=⟨grid.val.val,frames.val⟩,trace:=grid.trace++frames.trace}

 theorem buildStoredNamedSupportFrameGrid_cost (supports : Array (ℝ×ℝ)) (width : ℕ)
    (hpos : ∀p∈supports.toList,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈supports.toList,p.2≤p.1*(2:ℝ)^width) :
    (buildStoredNamedSupportFrameGrid supports width hpos hw).cost≤
      3*Nat.clog 2 (supports.size+2)*supports.size+
      (48+5*(width+1)+64*(Nat.clog 2 ((buildStoredNamedSupportFrameGrid supports width hpos hw).val.grid.len+2)+1))*supports.size := by
  let grid:=buildUniformWidthGrid width supports.toList hpos hw
  let build:=fun name : Fin supports.size=>
    buildStoredSupportFrame grid.val.val supports[name.val] width
      (hpos _ (frameSupport_mem supports name)) (hw _ (frameSupport_mem supports name))
      (grid.val.property _ (frameSupport_mem supports name))
  let frames:=buildDependentTable build
  have hg:=buildUniformWidthGrid_cost width supports.toList hpos hw
  change grid.cost≤_ at hg
  simp only [Array.length_toList] at hg
  have hs : ((List.finRange supports.size).map (fun name=>(build name).cost)).sum≤
      ((List.finRange supports.size).map (fun _=>36+64*(Nat.clog 2 (grid.val.val.len+2)+1))).sum := by
    apply List.sum_le_sum
    intro name hm
    exact buildStoredSupportFrame_cost _ _ _ _ _ _
  simp only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul] at hs
  have hc : frames.cost≤supports.size*(38+64*(Nat.clog 2 (grid.val.val.len+2)+1)) := by
    change (buildDependentTable build).cost≤_
    rw [buildDependentTable_cost]
    nlinarith
  unfold buildStoredNamedSupportFrameGrid
  simp only [Comp.cost,List.length_append]
  change grid.cost+frames.cost≤3*Nat.clog 2 (supports.size+2)*supports.size+
    (48+5*(width+1)+64*(Nat.clog 2 (grid.val.val.len+2)+1))*supports.size
  nlinarith
end SSSP.Local
