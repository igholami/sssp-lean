import SSSP.Local.ClassedRecordedJoinForest
import SSSP.Primitives.KruskalNodeHeights
import SSSP.Primitives.DependentTableValues
import SSSP.Local.RecordedForestGrid

/-! Read each nonzero merge node's integer event class by its allocating event
position. This materializes the height-class cache in linear work without a
binary search in the global real grid. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem SortedRecordForestData.height_record {n : ℕ} {records : List (LocalJoinRecord n)}
    (stored : SortedRecordForestData records) (u : Fin (n+records.length)) :
    stored.merges.height u=0 ∨∃i : Fin records.length,
      u.val=n+i.val ∧stored.merges.height u=records[i.val].2.2 :=by
  have ho:=buildKruskalMerges_height_origin_node (buildEnumeratedKruskalLeaves records).val
    (enumerateKruskalEvents records).val u
  rw [←stored.merges_eq] at ho
  rcases ho with hzero|⟨event,he,hnode,hheight⟩
  · exact Or.inl hzero
  · right
    obtain ⟨j,hj,hget⟩:=List.getElem_of_mem he
    have hjr : j<records.length :=by simpa only [enumerateKruskalEvents_length] using hj
    have hnodej:=enumerateKruskalEvents_node_at records j hjr
    rw [hget] at hnodej
    have hu : u.val=n+j :=(congrArg Fin.val hnode).symm.trans hnodej
    have hmap:=congrArg (fun values : List (WeightedMergeRecord n)=>values[j]?) (enumerateKruskalEvents_records records)
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hjr,Option.map_some] at hmap
    have hp:=Option.some.inj hmap
    rw [hget] at hp
    have hw : event.weight=records[j].2.2 :=congrArg (fun r : WeightedMergeRecord n=>r.2.2) hp
    exact ⟨⟨j,hjr⟩,hu,hheight.trans hw⟩

 theorem ClassedRecordedJoinForest.height_index {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+output.records.length)) (hp : 0<output.raw.merges.height u) :
    n≤u.val ∧u.val-n<output.ordered.length ∧
      ∀hb : u.val-n<output.ordered.length,
        output.raw.merges.height u=(output.ordered[u.val-n]'hb).lower :=by
  rcases output.raw.height_record u with hzero|⟨i,hu,hw⟩
  · exact False.elim ((ne_of_gt hp) hzero)
  · have hlen : output.records.length=output.ordered.length :=by
      have hh:=congrArg List.length output.records_eq
      simpa only [List.length_map] using hh
    have hoff : u.val-n=i.val :=by omega
    refine ⟨by omega,by have hi:=i.isLt;omega,?_⟩
    intro hb
    have hi : i.val<output.ordered.length :=by rw [←hlen];exact i.isLt
    have hm:=congrArg (fun values : List (LocalJoinRecord n)=>values[i.val]?) output.records_eq
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hi,Option.map_some] at hm
    have hr:=Option.some.inj hm
    have hweight : output.records[i.val].2.2=output.ordered[i.val].lower :=
      congrArg (fun r : LocalJoinRecord n=>r.2.2) hr
    have hindex : (⟨u.val-n,hb⟩ : Fin output.ordered.length)=⟨i.val,hi⟩ :=Fin.ext hoff
    have he:=congrArg (fun j : Fin output.ordered.length=>(output.ordered[j.val]'j.isLt).lower) hindex
    exact (hw.trans hweight).trans he.symm

noncomputable def readClassedForestHeightClass {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+output.records.length)) : Comp (Option (Fin grid.len)) :=by
  let height:=Comp.emit .arrayRead (output.raw.merges.height u)
  let positive:=Comp.realLt 0 height.val
  let branch:=Comp.emit .branch positive.val
  let run : Comp (Option (Fin grid.len)) :=if hp : branch.val=true then by
      have hpos : 0<output.raw.merges.height u :=of_decide_eq_true hp
      have hb : u.val-n<output.ordered.length :=(output.height_index u hpos).2.1
      let offset:=Comp.emit .wordSub (u.val-n)
      let id:=Comp.emit .arrayRead (output.ordered[offset.val]'hb).classID
      let stored:=Comp.emit .arrayWrite (some id.val)
      exact {val:=stored.val,trace:=offset.trace++id.trace++stored.trace}
    else Comp.emit .arrayWrite none
  exact {val:=run.val,trace:=height.trace++positive.trace++branch.trace++run.trace}

 theorem readClassedForestHeightClass_val {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+output.records.length)) :
    (readClassedForestHeightClass output u).val=
      if hp : 0<output.raw.merges.height u then
        some (output.ordered[u.val-n]'(output.height_index u hp).2.1).classID else none :=by
  unfold readClassedForestHeightClass
  simp only [Comp.emit_val,Comp.realLt]
  by_cases hp : 0<output.raw.merges.height u <;>
    simp only [hp,decide_true,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val]

 theorem readClassedForestHeightClass_positive {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+output.records.length)) (hp : 0<output.raw.merges.height u) :
    ∃i : Fin grid.len,(readClassedForestHeightClass output u).val=some i ∧
      output.raw.merges.height u=grid.base i :=by
  let event:=output.ordered[u.val-n]'(output.height_index u hp).2.1
  refine ⟨event.classID,?_,?_⟩
  · rw [readClassedForestHeightClass_val]
    simp only [hp,↓reduceDIte]
    rfl
  · exact ((output.height_index u hp).2.2 _).trans event.lower_eq

 theorem readClassedForestHeightClass_zero {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+output.records.length)) (hz : output.raw.merges.height u=0) :
    (readClassedForestHeightClass output u).val=none :=by
  rw [readClassedForestHeightClass_val]
  have hn : ¬0<output.raw.merges.height u :=by rw [hz];exact lt_irrefl _
  simp only [hn,↓reduceDIte]

 theorem readClassedForestHeightClass_cost {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events)
    (u : Fin (n+output.records.length)) :
    (readClassedForestHeightClass output u).cost≤6 :=by
  unfold readClassedForestHeightClass
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.realLt,List.length_cons,List.length_nil]
  split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

noncomputable def buildClassedForestHeightClasses {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    Comp (Fin (n+output.records.length)→Option (Fin grid.len)) :=
  buildDependentTable (readClassedForestHeightClass output)

 theorem buildClassedForestHeightClasses_cost {grid : DoublingGrid} {n : ℕ}
    {events : List (ClassifiedJoinRecord grid n)} (output : ClassedRecordedJoinForest events) :
    (buildClassedForestHeightClasses output).cost≤8*(n+output.records.length) :=by
  rw [buildClassedForestHeightClasses,buildDependentTable_cost]
  have hs : ∀nodes : List (Fin (n+output.records.length)),
      (nodes.map (fun u=>(readClassedForestHeightClass output u).cost)).sum≤6*nodes.length :=by
    intro nodes
    induction nodes with
    | nil =>rfl
    | cons u rest ih =>
      have hc:=readClassedForestHeightClass_cost output u
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have hh:=hs (List.finRange (n+output.records.length))
  rw [List.length_finRange] at hh
  omega

end SSSP.Local
