import SSSP.Local.NamedSupportCatalogue

/-! Raw LCA names are translated through the actually packed identifier cache.
Queries read retained per-support windows and search only their local span. -/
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

namespace NamedSupportCatalogue
variable (data : NamedSupportCatalogue rows)

/-- Proof-only reference to the stored dense ID; the reader below consumes the
actual optional identifier array and copies its stored word. -/
def nameIndex (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) : Fin data.supports.size :=
  let id:=data.packing.identifier name hv
  ⟨id.val,by rw [data.support_size,←data.packing_size];exact id.isLt⟩

theorem support_at_name (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) :
    ∃row∈rows,row.name=name ∧data.supports[(data.nameIndex name hv).val]=row.interval := by
  let id:=data.packing.identifier name hv
  have hr : id.val < rows.length :=by rw [←data.packing_size];exact id.isLt
  let row:=rows[id.val]'hr
  have hm : row∈rows :=List.getElem_mem hr
  have hn : row.name=name :=by
    have hh:=congrArg (fun list : List (Fin keys) =>list[id.val]?) data.packing.inverse_eq
    simp only [Array.getElem?_toList,Array.getElem?_eq_getElem id.isLt,List.getElem?_map,
      List.getElem?_eq_getElem hr,Option.map_some] at hh
    have he:=Option.some.inj hh
    exact he.symm.trans (data.packing.inverse_lookup name hv)
  have hi : id.val < data.supports.size :=by rw [data.support_size];exact hr
  have hs : data.supports[id.val]'hi=row.interval :=by
    have hh:=congrArg (fun list : List (ℝ×ℝ) =>list[id.val]?) data.supports_eq
    simp only [Array.getElem?_toList,Array.getElem?_eq_getElem hi,List.getElem?_map,
      List.getElem?_eq_getElem hr,Option.map_some] at hh
    exact Option.some.inj hh
  exact ⟨row,hm,hn,hs⟩

end NamedSupportCatalogue

structure CachedRawNameWindow (data : NamedSupportCatalogue rows) (grid : DoublingGrid) (width : ℕ)
    (windows : ∀id : Fin data.supports.size,StoredSupportWindow grid data.supports[id.val] width)
    (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) where
  dense : Fin data.supports.size
  dense_eq : dense=data.nameIndex name hv
  lo : ℕ
  hi : ℕ
  lo_eq : lo=(windows dense).lo
  hi_eq : hi=(windows dense).hi

noncomputable def readCachedRawNameWindow (data : NamedSupportCatalogue rows) (grid : DoublingGrid) (width : ℕ)
    (windows : ∀id : Fin data.supports.size,StoredSupportWindow grid data.supports[id.val] width)
    (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) :
    Comp (CachedRawNameWindow data grid width windows name hv) := by
  let lookup:=readPackedVertex data.packing name hv
  let dense : Fin data.supports.size:=⟨lookup.val.val.val,by
    rw [data.support_size,←data.packing_size]
    exact lookup.val.val.isLt⟩
  let window:=Comp.emit .arrayRead (windows dense)
  let lower:=Comp.emit .arrayRead window.val.lo
  let upper:=Comp.emit .arrayRead window.val.hi
  let stored:=Comp.emitN .arrayWrite 3 (dense,lower.val,upper.val)
  have hid : lookup.val.val.val=(data.packing.identifier name hv).val :=
    congrArg (fun id : Fin data.packing.inverse.size =>id.val) lookup.val.property
  have he : dense=data.nameIndex name hv :=Fin.ext hid
  exact {
    val:= {
      dense:=stored.val.1
      dense_eq:=he
      lo:=stored.val.2.1
      hi:=stored.val.2.2
      lo_eq:=rfl
      hi_eq:=rfl }
    trace:=lookup.trace++window.trace++lower.trace++upper.trace++stored.trace }

theorem readCachedRawNameWindow_cost (data : NamedSupportCatalogue rows) (grid : DoublingGrid) (width : ℕ)
    (windows : ∀id : Fin data.supports.size,StoredSupportWindow grid data.supports[id.val] width)
    (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) :
    (readCachedRawNameWindow data grid width windows name hv).cost=9 := by
  unfold readCachedRawNameWindow
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,
    List.length_nil,List.length_replicate]
  change (readPackedVertex data.packing name hv).cost+1+1+1+3=9
  rw [readPackedVertex_cost]

noncomputable def classifyCachedNamedWeight (data : NamedSupportCatalogue rows) (grid : DoublingGrid) (width : ℕ)
    (windows : ∀id : Fin data.supports.size,StoredSupportWindow grid data.supports[id.val] width)
    (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) (weight : ℝ)
    (hw : data.supports[(data.nameIndex name hv).val].1 ≤ weight ∧weight ≤ data.supports[(data.nameIndex name hv).val].2) :
    Comp {id : Fin grid.len //grid.base id ≤ weight ∧weight < 2*grid.base id} := by
  let window:=readCachedRawNameWindow data grid width windows name hv
  let classified:=classifyStoredGrid grid window.val.lo window.val.hi weight
  have hc : classified.val < grid.len ∧∀hb : classified.val < grid.len,
      grid.base ⟨classified.val,hb⟩ ≤ weight ∧weight < 2*grid.base ⟨classified.val,hb⟩ :=by
    have hw' : data.supports[window.val.dense.val].1 ≤ weight ∧weight ≤ data.supports[window.val.dense.val].2 :=by
      have he:=congrArg (fun id : Fin data.supports.size =>data.supports[id.val]'id.isLt) window.val.dense_eq
      exact (congrArg (fun interval : ℝ×ℝ =>interval.1 ≤ weight ∧weight ≤ interval.2) he).mpr hw
    obtain ⟨i,hl,hu,hlo,hhi⟩:=(windows window.val.dense).coverage weight hw'.1 hw'.2
    have hlo' : window.val.lo ≤ i.val :=by rw [window.val.lo_eq];exact hlo
    have hhi' : i.val ≤ window.val.hi :=by rw [window.val.hi_eq];exact hhi
    have he : classified.val=i.val :=classifyStoredGrid_correct grid _ _ weight i hl hu hlo' hhi'
    refine ⟨by rw [he];exact i.isLt,?_⟩
    intro hb
    have hi : (⟨classified.val,hb⟩ : Fin grid.len)=i :=Fin.ext he
    rw [hi]
    exact ⟨hl,hu⟩
  exact {val:=⟨⟨classified.val,hc.1⟩,hc.2 hc.1⟩,trace:=window.trace++classified.trace}

theorem classifyCachedNamedWeight_cost (data : NamedSupportCatalogue rows) (grid : DoublingGrid) (width : ℕ)
    (windows : ∀id : Fin data.supports.size,StoredSupportWindow grid data.supports[id.val] width)
    (name : Fin keys) (hv : name∈rows.map NamedSupportRow.name) (weight : ℝ)
    (hw : data.supports[(data.nameIndex name hv).val].1 ≤ weight ∧weight ≤ data.supports[(data.nameIndex name hv).val].2) :
    (classifyCachedNamedWeight data grid width windows name hv weight hw).cost ≤ 
      25+32*(Nat.clog 2 (width+2)+1) := by
  let window:=readCachedRawNameWindow data grid width windows name hv
  have hs : window.val.hi-window.val.lo ≤ width :=by
    rw [window.val.hi_eq,window.val.lo_eq]
    exact (windows window.val.dense).span
  have hl:=Nat.clog_mono_right 2 (show window.val.hi-window.val.lo+2 ≤ width+2 by omega)
  have hc:=classifyStoredGrid_cost grid window.val.lo window.val.hi weight
  unfold classifyCachedNamedWeight
  simp only [Comp.cost,List.length_append]
  change window.cost+(classifyStoredGrid grid window.val.lo window.val.hi weight).cost ≤ _
  have hwc : window.cost=9 :=readCachedRawNameWindow_cost data grid width windows name hv
  omega

end SSSP.Local
