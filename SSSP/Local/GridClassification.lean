import SSSP.Local.GridDefinitions
import SSSP.Primitives.BinarySearch

/-! Classification consumes stored grid registers and computes every doubled
comparison threshold by an actual addition. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def storedGridTestReference (grid : DoublingGrid) (x : ℝ) (mid : ℕ) : Comp Bool :=
  if hm : mid < grid.len then
    Comp.bind (Comp.emit .arrayRead (grid.base ⟨mid,hm⟩)) fun base =>
    Comp.bind (Comp.realAdd base base) fun twice => Comp.realLt x twice
  else Comp.pure true

noncomputable def storedGridTest (grid : DoublingGrid) (x : ℝ) (mid : ℕ) : Comp Bool :=by
  let size:=Comp.emit .arrayRead grid.len
  let valid:=Comp.emit .wordCmp (decide (mid<size.val))
  let branch:=Comp.emit .branch valid.val
  let run : Comp Bool :=if h : branch.val=true then by
      have hm : mid<grid.len :=of_decide_eq_true h
      let address:=Comp.emit .wordAdd (mid+3)
      let offset:=Comp.emit .wordSub (address.val-3)
      have ho : offset.val=mid :=Nat.add_sub_cancel mid 3
      let base:=Comp.emit .arrayRead (grid.base ⟨offset.val,by rw [ho];exact hm⟩)
      let twice:=Comp.realAdd base.val base.val
      let compared:=Comp.realLt x twice.val
      exact {val:=compared.val,trace:=address.trace++offset.trace++base.trace++twice.trace++compared.trace}
    else Comp.pure true
  exact {val:=run.val,trace:=size.trace++valid.trace++branch.trace++run.trace}

theorem storedGridTest_val (grid : DoublingGrid) (x : ℝ) (mid : ℕ) :
    (storedGridTest grid x mid).val=(storedGridTestReference grid x mid).val :=by
  by_cases hm : mid<grid.len
  · simp [storedGridTest,storedGridTestReference,hm,Comp.bind_val',Comp.emit_val]
  · simp [storedGridTest,storedGridTestReference,hm,Comp.bind_val',Comp.emit_val]

theorem storedGridTest_cost (grid : DoublingGrid) (x : ℝ) (mid : ℕ) :
    (storedGridTest grid x mid).cost≤8 :=by
  by_cases hm : mid<grid.len
  · simp [storedGridTest,hm,Comp.cost,Comp.emit,Comp.realAdd,Comp.realLt]
  · simp [storedGridTest,hm,Comp.cost,Comp.emit,Comp.realAdd,Comp.realLt,Comp.pure]

noncomputable def classifyStoredGrid (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ) : Comp ℕ :=
  Comp.bind (Comp.emit .call ()) fun _=>binarySearch (storedGridTest grid x) lo hi

theorem storedGridTest_class (grid : DoublingGrid) (x : ℝ) (i : Fin grid.len)
    (hx : grid.base i ≤ x) (hu : x < 2*grid.base i) (mid : ℕ) :
    (storedGridTest grid x mid).val = decide (i.val ≤ mid) := by
  rw [storedGridTest_val]
  unfold storedGridTestReference
  split_ifs with hm
  · simp only [Comp.bind_val', Comp.emit_val, Comp.realAdd_val, Comp.realLt]
    have htest : (x < grid.base ⟨mid,hm⟩ + grid.base ⟨mid,hm⟩) ↔ i.val ≤ mid := by
      constructor
      · intro hlt
        by_contra hnot
        have hstep := grid.base_strictMono (i := ⟨mid,hm⟩) (j := i) (show mid < i.val by omega)
        linarith
      · intro hi
        by_cases he : i.val = mid
        · have hie : i = (⟨mid,hm⟩ : Fin grid.len) := Fin.ext he
          rw [←hie]
          linarith
        · have hstep := grid.base_strictMono (i := i) (j := ⟨mid,hm⟩) (show i.val < mid by omega)
          have hp := grid.base_pos i
          linarith
    by_cases hle : i.val ≤ mid
    · have hlt := htest.mpr hle
      simp only [hle,hlt,decide_true]
    · have hlt : ¬ x < grid.base ⟨mid,hm⟩ + grid.base ⟨mid,hm⟩ :=
        fun h => hle (htest.mp h)
      simp only [hle,hlt,decide_false]
  · have hle : i.val ≤ mid := by omega
    simp [Comp.pure_val,hle]

theorem classifyStoredGrid_correct (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ)
    (i : Fin grid.len) (hx : grid.base i ≤ x) (hu : x<2*grid.base i)
    (hlo : lo ≤ i.val) (hhi : i.val ≤ hi) :
    (classifyStoredGrid grid lo hi x).val=i.val :=by
  simp only [classifyStoredGrid,Comp.bind_val',Comp.emit_val]
  exact binarySearch_correct (storedGridTest grid x) i.val lo hi
    (storedGridTest_class grid x i hx hu) hlo hhi

theorem classifyStoredGrid_cost (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ) :
    (classifyStoredGrid grid lo hi x).cost≤32*(Nat.clog 2 (hi-lo+2)+1)+16 :=by
  have h:=binarySearch_cost (storedGridTest grid x) 8 lo hi (storedGridTest_cost grid x)
  simp only [classifyStoredGrid,Comp.bind_cost',Comp.emit_cost]
  omega

end SSSP.Local
