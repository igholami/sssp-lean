import SSSP.Local.NamedSupportLookup
import SSSP.Local.StoredNamedSupportFrameGrid

/-! Narrow named searches also cover values down to the retained grid lower
class, including significant block weights below the original support start. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {states edges keys blocks N : ℕ}
    {names : Fin blocks →Option (NamedAttachmentRecord states edges keys)}
    {keyValues : Fin keys →ℝ} {scales : Fin blocks →ℝ}
    {alignment : ComputedBlockAlignment N names keyValues scales}
    {rows : List (NamedSupportRow N names keyValues scales alignment)}

noncomputable def classifyCachedFramedWeight (data : NamedSupportCatalogue rows) (grid : DoublingGrid) (width : ℕ)
    (frames : ∀id : Fin data.supports.size,StoredSupportFrame grid data.supports[id.val] width)
    (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) (weight : ℝ)
    (hw : grid.base ⟨(frames (data.nameIndex name hv)).window.lo,(frames (data.nameIndex name hv)).lower_valid⟩ ≤ weight ∧
      weight ≤ data.supports[(data.nameIndex name hv).val].2) :
    Comp {id : Fin grid.len //grid.base id ≤ weight ∧weight < 2*grid.base id} := by
  let windows:=fun id =>(frames id).window
  let window:=readCachedRawNameWindow data grid width windows name hv
  let classified:=classifyStoredGrid grid window.val.lo window.val.hi weight
  have hc : classified.val < grid.len ∧∀hb : classified.val < grid.len,
      grid.base ⟨classified.val,hb⟩ ≤ weight ∧weight < 2*grid.base ⟨classified.val,hb⟩ :=by
    obtain ⟨i,hl,hu,hlo,hhi⟩:=(frames (data.nameIndex name hv)).extended_coverage weight hw.1 hw.2
    have hlo' : window.val.lo ≤ i.val :=by
      have he:=congrArg (fun id : Fin data.supports.size =>(frames id).window.lo) window.val.dense_eq
      exact (window.val.lo_eq.trans he).le.trans hlo
    have hhi' : i.val ≤ window.val.hi :=by
      have he:=congrArg (fun id : Fin data.supports.size =>(frames id).window.hi) window.val.dense_eq
      exact hhi.trans (window.val.hi_eq.trans he).symm.le
    have he : classified.val=i.val :=classifyStoredGrid_correct grid _ _ weight i hl hu hlo' hhi'
    refine ⟨by rw [he];exact i.isLt,?_⟩
    intro hb
    have hi : (⟨classified.val,hb⟩ : Fin grid.len)=i :=Fin.ext he
    rw [hi]
    exact ⟨hl,hu⟩
  exact {val:=⟨⟨classified.val,hc.1⟩,hc.2 hc.1⟩,trace:=window.trace++classified.trace}

theorem classifyCachedFramedWeight_cost (data : NamedSupportCatalogue rows) (grid : DoublingGrid) (width : ℕ)
    (frames : ∀id : Fin data.supports.size,StoredSupportFrame grid data.supports[id.val] width)
    (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) (weight : ℝ)
    (hw : grid.base ⟨(frames (data.nameIndex name hv)).window.lo,(frames (data.nameIndex name hv)).lower_valid⟩ ≤ weight ∧
      weight ≤ data.supports[(data.nameIndex name hv).val].2) :
    (classifyCachedFramedWeight data grid width frames name hv weight hw).cost ≤ 25+32*(Nat.clog 2 (width+2)+1) := by
  let windows:=fun id =>(frames id).window
  let window:=readCachedRawNameWindow data grid width windows name hv
  have hs : window.val.hi-window.val.lo ≤ width :=by
    rw [window.val.hi_eq,window.val.lo_eq]
    exact (frames window.val.dense).window.span
  have hl:=Nat.clog_mono_right 2 (show window.val.hi-window.val.lo+2 ≤ width+2 by omega)
  have hc:=classifyStoredGrid_cost grid window.val.lo window.val.hi weight
  have hwc : window.cost=9 :=readCachedRawNameWindow_cost data grid width windows name hv
  unfold classifyCachedFramedWeight
  simp only [Comp.cost,List.length_append]
  change window.cost+(classifyStoredGrid grid window.val.lo window.val.hi weight).cost ≤ _
  omega

end SSSP.Local
