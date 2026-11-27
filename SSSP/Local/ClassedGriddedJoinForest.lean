import SSSP.Local.ClassedForestHeightClasses
import SSSP.Local.RoundedForestHeights

/-! Feed the actual class-ordered rounded forest and its directly read class
cache to the existing flatten/prune interface. Neither a second real sort nor
a fresh global grid search is executed by this adapter. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem ClassedRecordedJoinForest.source_width {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    n+output.records.length=n+(sortLocalJoinRecords output.source.records).val.length :=
  recordedJoinForestOfOrder_width (sortLocalJoinRecords_eq_self output.records output.records_sorted).symm output.raw

 theorem ClassedRecordedJoinForest.source_height {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+output.records.length)) :
    output.source.merges.height (Fin.cast output.source_width u)=output.raw.merges.height u :=
  recordedJoinForestOfOrder_height (sortLocalJoinRecords_eq_self output.records output.records_sorted).symm output.raw u

noncomputable def gridClassedRecordedJoinForest {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    Comp (GriddedJoinForest n) :=by
  let classes:=buildClassedForestHeightClasses output
  have hclasses : ∀u,classes.val u=(readClassedForestHeightClass output u).val :=
    buildDependentTable_val (readClassedForestHeightClass output)
  let stored : GriddedJoinForest n := {
    source:=output.source
    grid:=grid
    classes:=fun u=>(classes.val (Fin.cast output.source_width.symm u)).map Fin.val
    positive_class:=by
      intro u hp
      let actual:=Fin.cast output.source_width.symm u
      have hcast : Fin.cast output.source_width actual=u :=Fin.ext rfl
      have hh : output.source.merges.height u=output.raw.merges.height actual :=
        (congrArg output.source.merges.height hcast).symm.trans (output.source_height actual)
      have hp' : 0<output.raw.merges.height actual :=by rw [←hh];exact hp
      obtain ⟨i,hi,hheight⟩:=readClassedForestHeightClass_positive output actual hp'
      refine ⟨i,?_,?_,?_⟩
      · change (classes.val actual).map Fin.val=some i.val
        rw [hclasses,hi]
        rfl
      · exact (hh.trans hheight).ge
      · rw [hh,hheight]
        have hiPos:=grid.base_pos i
        linarith
    zero_none:=by
      intro u hz
      let actual:=Fin.cast output.source_width.symm u
      have hcast : Fin.cast output.source_width actual=u :=Fin.ext rfl
      have hh : output.source.merges.height u=output.raw.merges.height actual :=
        (congrArg output.source.merges.height hcast).symm.trans (output.source_height actual)
      have hz' : output.raw.merges.height actual=0 :=hh.symm.trans hz
      change (classes.val actual).map Fin.val=none
      rw [hclasses,readClassedForestHeightClass_zero output actual hz']
      rfl }
  exact {val:=stored,trace:=classes.trace}

theorem gridClassedRecordedJoinForest_positive_exact {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+(sortLocalJoinRecords output.source.records).val.length))
    (hp : 0<output.source.merges.height u) :
    ∃i : Fin grid.len,(gridClassedRecordedJoinForest output).val.classes u=some i.val ∧
      output.source.merges.height u=grid.base i :=by
  let classes:=buildClassedForestHeightClasses output
  let actual:=Fin.cast output.source_width.symm u
  have hcast : Fin.cast output.source_width actual=u :=Fin.ext rfl
  have hh : output.source.merges.height u=output.raw.merges.height actual :=
    (congrArg output.source.merges.height hcast).symm.trans (output.source_height actual)
  have hp' : 0<output.raw.merges.height actual :=by rw [←hh];exact hp
  obtain ⟨i,hi,hheight⟩:=readClassedForestHeightClass_positive output actual hp'
  refine ⟨i,?_,hh.trans hheight⟩
  change (classes.val actual).map Fin.val=some i.val
  have hc : classes.val actual=(readClassedForestHeightClass output actual).val :=
    buildDependentTable_val (readClassedForestHeightClass output) actual
  rw [hc,hi]
  rfl

 theorem gridClassedRecordedJoinForest_rounded_eq {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (hn : ∀u,0≤(gridClassedRecordedJoinForest output).val.source.merges.height u)
    (u : Fin (n+(sortLocalJoinRecords output.source.records).val.length)) :
    roundedForestHeight (gridClassedRecordedJoinForest output).val hn u=output.source.merges.height u :=by
  by_cases hp : 0<output.source.merges.height u
  · obtain ⟨i,hi,hh⟩:=gridClassedRecordedJoinForest_positive_exact output u hp
    exact (roundedForestHeight_of_class (gridClassedRecordedJoinForest output).val hn u i hi).trans hh.symm
  · have hz : output.source.merges.height u=0 :=le_antisymm (not_lt.mp hp) (hn u)
    rw [roundedForestHeight_zero (gridClassedRecordedJoinForest output).val hn u hz]
    exact hz.symm

 theorem gridClassedRecordedJoinForest_cost {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    (gridClassedRecordedJoinForest output).cost≤8*(n+output.records.length) :=
  buildClassedForestHeightClasses_cost output

structure ClassedGriddedJoinForest {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) where
  source : ClassedRecordedJoinForest events
  gridded : GriddedJoinForest n
  source_eq : gridded.source=source.source
  grid_eq : gridded.grid=grid
  rounded_eq : ∀(hn : ∀u,0≤gridded.source.merges.height u) u,
    roundedForestHeight gridded hn u=gridded.source.merges.height u

noncomputable def buildClassedGriddedJoinForest {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) : Comp (ClassedGriddedJoinForest events) :=
  Comp.bind (buildClassedRecordedJoinForest events) fun source =>
    let gridded:=gridClassedRecordedJoinForest source
    {val:=⟨source,gridded.val,rfl,rfl,gridClassedRecordedJoinForest_rounded_eq source⟩,trace:=gridded.trace}

 theorem buildClassedGriddedJoinForest_cost {grid : DoublingGrid} {n : ℕ}
    (events : List (ClassifiedJoinRecord grid n)) (hn : 1≤n) :
    (buildClassedGriddedJoinForest events).cost≤
      2*grid.len+127*events.length+3*n*ufB1 n+48*n+1 :=by
  let source:=buildClassedRecordedJoinForest events
  have hs:=buildClassedRecordedJoinForest_cost events hn
  have hc:=gridClassedRecordedJoinForest_cost source.val
  have hl : source.val.records.length=events.length :=by
    have he:=congrArg List.length source.val.records_eq
    simp only [List.length_map] at he
    exact he.trans source.val.ordered_perm.length_eq
  rw [hl] at hc
  simp only [buildClassedGriddedJoinForest,Comp.bind_cost']
  change source.cost+(gridClassedRecordedJoinForest source.val).cost≤_
  change source.cost≤_ at hs
  omega

end SSSP.Local
