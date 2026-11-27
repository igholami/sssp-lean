import SSSP.Routing.RetainedRealSortPasses
import SSSP.Routing.RetainedRealListPass

/-! Checked value properties of the actual width-doubling driver. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem runRealSortPasses_perm {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (columns : RetainedRealSortColumns n live) :
    (runRealSortPasses readWeight width positiveWidth columns).val.current.cells.toList.Perm columns.current.cells.toList :=by
  by_cases done : n≤width
  · rw [runRealSortPasses]
    simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.pure_val]
    exact List.Perm.refl _
  · have short : width<n :=by omega
    let zero:=Comp.emit .wordAdd (0:ℕ)
    let pass:=Comp.invoke fun _=>mergeRealPass columns.current columns.currentOwned readWeight width positiveWidth
      zero.val (by change 0≤n;omega) columns.auxiliary columns.auxiliaryOwned columns.separate
    let next : RetainedRealSortColumns n live:={
      current:=pass.val.val
      auxiliary:=columns.current
      currentOwned:=by refine ⟨?_,columns.auxiliaryOwned.2⟩;rw [pass.val.property];exact columns.auxiliaryOwned.1
      auxiliaryOwned:=columns.currentOwned
      separate:=by
        rw [pass.val.property]
        rcases columns.separate with forward|backward
        · exact Or.inr forward
        · exact Or.inl backward }
    have firstPerm:=mergeRealPass_perm columns.current columns.currentOwned readWeight width positiveWidth
      columns.auxiliary columns.auxiliaryOwned columns.separate
    have tail:=runRealSortPasses_perm readWeight (width+width) (by omega) next
    have result:=tail.trans firstPerm
    rw [runRealSortPasses]
    simp only [Comp.emit_val,done,decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [next,pass,zero] at result
    simpa only [Comp.invoke_val,Comp.emit_val] using result
termination_by n-width
decreasing_by change n-(width+width)<n-width;omega

theorem runRealSortPasses_sorted {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (columns : RetainedRealSortColumns n live)
    (sorted : RealSortedRuns (fun row=>(readWeight row).val) width columns.current.cells.toList) :
    (runRealSortPasses readWeight width positiveWidth columns).val.current.cells.toList.Pairwise
      (fun a b=>(readWeight a).val≤(readWeight b).val) :=by
  by_cases done : n≤width
  · rw [runRealSortPasses]
    simp only [Comp.emit_val,done,decide_true,↓reduceDIte,Comp.pure_val]
    exact sorted.all (by rw [Array.length_toList,columns.current.size_eq];exact done)
  · have short : width<n :=by omega
    let zero:=Comp.emit .wordAdd (0:ℕ)
    let pass:=Comp.invoke fun _=>mergeRealPass columns.current columns.currentOwned readWeight width positiveWidth
      zero.val (by change 0≤n;omega) columns.auxiliary columns.auxiliaryOwned columns.separate
    let next : RetainedRealSortColumns n live:={
      current:=pass.val.val
      auxiliary:=columns.current
      currentOwned:=by refine ⟨?_,columns.auxiliaryOwned.2⟩;rw [pass.val.property];exact columns.auxiliaryOwned.1
      auxiliaryOwned:=columns.currentOwned
      separate:=by
        rw [pass.val.property]
        rcases columns.separate with forward|backward
        · exact Or.inr forward
        · exact Or.inl backward }
    have actual:=mergeRealPass_sorted columns.current columns.currentOwned readWeight width positiveWidth
      columns.auxiliary columns.auxiliaryOwned columns.separate sorted
    have nextSorted : RealSortedRuns (fun row=>(readWeight row).val) (width+width) next.current.cells.toList :=by
      simpa only [next,pass,zero,Comp.invoke_val,Comp.emit_val] using actual
    have tail:=runRealSortPasses_sorted readWeight (width+width) (by omega) next nextSorted
    rw [runRealSortPasses]
    simp only [Comp.emit_val,done,decide_false,Bool.false_eq_true,↓reduceDIte]
    dsimp only [next,pass,zero] at tail
    simpa only [Comp.invoke_val,Comp.emit_val] using tail
termination_by n-width
decreasing_by change n-(width+width)<n-width;omega

end SSSP.Routing
