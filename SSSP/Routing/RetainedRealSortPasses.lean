import SSSP.Routing.RetainedRealMergePass

/-! Bottom-up comparison sorting keeps two current, disjoint scalar columns.
Actual width doubling controls progress. No logarithm, power, native list
length, recursive split, or deferred merge stack initializes this driver. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

structure RetainedRealSortColumns {capacity : ℕ} (n : ℕ) (live : List (ScalarSpan capacity)) where
  current : RetainedScalarArray capacity (Fin n) n
  auxiliary : RetainedScalarArray capacity (Fin n) n
  currentOwned : ScalarArrayOwnership live current
  auxiliaryOwned : ScalarArrayOwnership live auxiliary
  separate : current.span.Disjoint auxiliary.span

noncomputable def runRealSortPasses {capacity n : ℕ} {live : List (ScalarSpan capacity)}
    (readWeight : Fin n→Comp ℝ) (width : ℕ) (positiveWidth : 0<width)
    (columns : RetainedRealSortColumns n live) : Comp (RetainedRealSortColumns n live) :=by
  let tested:=Comp.emit .wordCmp (decide (n≤width))
  let branch:=Comp.emit .branch tested.val
  let run : Comp (RetainedRealSortColumns n live) :=if done : branch.val=true then Comp.pure columns else by
    have short : width<n :=by
      have ne : ¬n≤width :=by intro le;apply done;change decide (n≤width)=true;exact decide_eq_true le
      omega
    let zero:=Comp.emit .wordAdd (0:ℕ)
    let pass:=Comp.invoke fun _=>mergeRealPass columns.current columns.currentOwned readWeight width positiveWidth
      zero.val (by change 0≤n;omega) columns.auxiliary columns.auxiliaryOwned columns.separate
    let nextWidth:=Comp.emit .wordAdd (width+width)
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
    let rest:=runRealSortPasses readWeight nextWidth.val (by change 0<width+width;omega) next
    exact ⟨rest.val,zero.trace++pass.trace++nextWidth.trace++[Op.call]++rest.trace⟩
  exact ⟨run.val,tested.trace++branch.trace++run.trace⟩
termination_by n-width
decreasing_by change n-(width+width)<n-width;omega

end SSSP.Routing
