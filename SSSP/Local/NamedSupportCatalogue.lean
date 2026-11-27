import SSSP.Local.NamedSupportCollection
import SSSP.Local.StoredNamedSupportGrid
import SSSP.Primitives.PackedVertexReads
import SSSP.Primitives.EulerTourConstruction

/-! Pack the actually emitted positive-name supports and copy their real endpoints
into the array consumed by the shared grid builder. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {states edges keys blocks N : ℕ}
    {names : Fin blocks →Option (NamedAttachmentRecord states edges keys)}
    {keyValues : Fin keys →ℝ} {scales : Fin blocks →ℝ}
    {alignment : ComputedBlockAlignment N names keyValues scales}

noncomputable def copySupportNames : List (NamedSupportRow N names keyValues scales alignment) →Comp (List (Fin keys))
  | [] =>Comp.pure []
  | row::rest =>Comp.bind (Comp.emit .arrayRead row.name) fun name =>
      Comp.bind (copySupportNames rest) fun tail =>Comp.emit .arrayWrite (name::tail)

@[simp] theorem copySupportNames_val (rows : List (NamedSupportRow N names keyValues scales alignment)) :
    (copySupportNames rows).val=rows.map NamedSupportRow.name := by
  induction rows with
  | nil =>rfl
  | cons row rest ih =>simp only [copySupportNames,Comp.bind_val',Comp.emit_val,ih,List.map_cons]

@[simp] theorem copySupportNames_cost (rows : List (NamedSupportRow N names keyValues scales alignment)) :
    (copySupportNames rows).cost=2*rows.length := by
  induction rows with
  | nil =>rfl
  | cons row rest ih =>simp only [copySupportNames,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons];omega

noncomputable def copySupportIntervals :
    List (NamedSupportRow N names keyValues scales alignment) →Comp (List (ℝ×ℝ))
  | [] =>Comp.pure []
  | row::rest =>
    Comp.bind (Comp.emit .arrayRead row.interval.1) fun lower =>
    Comp.bind (Comp.emit .arrayRead row.interval.2) fun upper =>
    Comp.bind (Comp.emitN .arrayWrite 2 (lower,upper)) fun record =>
    Comp.bind (copySupportIntervals rest) fun tail =>Comp.emit .arrayWrite (record::tail)

@[simp] theorem copySupportIntervals_val (rows : List (NamedSupportRow N names keyValues scales alignment)) :
    (copySupportIntervals rows).val=rows.map NamedSupportRow.interval := by
  induction rows with
  | nil =>rfl
  | cons row rest ih =>simp only [copySupportIntervals,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,List.map_cons]

@[simp] theorem copySupportIntervals_cost (rows : List (NamedSupportRow N names keyValues scales alignment)) :
    (copySupportIntervals rows).cost=5*rows.length := by
  induction rows with
  | nil =>rfl
  | cons row rest ih =>simp only [copySupportIntervals,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      Comp.emitN_cost,Comp.emitN_val,ih,List.length_cons];omega

structure NamedSupportCatalogue (rows : List (NamedSupportRow N names keyValues scales alignment)) where
  packing : PackedVertexData (rows.map NamedSupportRow.name)
  supports : Array (ℝ×ℝ)
  supports_eq : supports.toList=rows.map NamedSupportRow.interval
  positive : ∀p∈supports.toList,0<p.1 ∧p.1≤p.2
  width : ∀p∈supports.toList,p.2≤p.1*(2 : ℝ)^(26*L N)

noncomputable def buildNamedSupportCatalogue
    (rows : List (NamedSupportRow N names keyValues scales alignment))
    (hn : (rows.map NamedSupportRow.name).Nodup) : Comp (NamedSupportCatalogue rows) := by
  let nameList:=copySupportNames rows
  have hn' : nameList.val.Nodup :=by rw [copySupportNames_val];exact hn
  let packed:=packVertices nameList.val hn'
  let intervals:=copySupportIntervals rows
  let array:=copyWordListToArray intervals.val (#[] : Array (ℝ×ℝ))
  have hp : nameList.val=rows.map NamedSupportRow.name :=copySupportNames_val rows
  let packing : PackedVertexData (rows.map NamedSupportRow.name) :=hp ▸ packed.val
  have ha : array.val.toList=rows.map NamedSupportRow.interval :=by
    have hh:=copyWordListToArray_val intervals.val (#[] : Array (ℝ×ℝ))
    simp only [Array.toList_empty,List.nil_append] at hh
    exact hh.trans (copySupportIntervals_val rows)
  exact {
    val := {
      packing:=packing
      supports:=array.val
      supports_eq:=ha
      positive:=by
        intro p hm
        rw [ha] at hm
        obtain ⟨row,hr,he⟩:=List.mem_map.mp hm
        rw [←he]
        exact row.positive
      width:=by
        intro p hm
        rw [ha] at hm
        obtain ⟨row,hr,he⟩:=List.mem_map.mp hm
        rw [←he]
        exact row.width }
    trace:=nameList.trace++packed.trace++intervals.trace++array.trace }

theorem buildNamedSupportCatalogue_cost
    (rows : List (NamedSupportRow N names keyValues scales alignment))
    (hn : (rows.map NamedSupportRow.name).Nodup) :
    (buildNamedSupportCatalogue rows hn).cost=2*keys+13*rows.length := by
  unfold buildNamedSupportCatalogue
  simp only [Comp.cost,List.length_append]
  change (copySupportNames rows).cost+(packVertices (copySupportNames rows).val _).cost+
    (copySupportIntervals rows).cost+(copyWordListToArray (copySupportIntervals rows).val (#[] : Array (ℝ×ℝ))).cost=_
  rw [copySupportNames_cost,packVertices_cost,copySupportIntervals_cost,copyWordListToArray_cost]
  simp only [copySupportNames_val,copySupportIntervals_val,List.length_map]
  omega

namespace NamedSupportCatalogue
variable {rows : List (NamedSupportRow N names keyValues scales alignment)} (data : NamedSupportCatalogue rows)

theorem support_size : data.supports.size=rows.length := by
  simpa only [Array.length_toList,List.length_map] using congrArg List.length data.supports_eq

theorem packing_size : data.packing.inverse.size=rows.length := by
  simpa only [Array.length_toList,List.length_map] using congrArg List.length data.packing.inverse_eq

noncomputable def buildGrid :=buildStoredNamedSupportGrid data.supports (26*L N) data.positive data.width

end NamedSupportCatalogue
end SSSP.Local
