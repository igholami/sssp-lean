import SSSP.Primitives.TerminalForestPruningMarks
import SSSP.Primitives.TerminalForestPruningCost
import SSSP.Primitives.PackedVertexEquiv
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

def scanRetainedIds {rawK : ℕ} (retained : Fin rawK→Bool) :
    List (Fin rawK)→Comp (List (Fin rawK))
  | []=>Comp.pure []
  | v::vs=>
      Comp.bind (Comp.emit .arrayRead (retained v)) fun flag=>
      Comp.bind (Comp.emit .branch flag) fun selected=>
      Comp.bind (scanRetainedIds retained vs) fun tail=>
        if selected then Comp.emit .arrayWrite (v::tail) else Comp.pure tail

theorem scanRetainedIds_val {rawK : ℕ} (retained : Fin rawK→Bool) (vs : List (Fin rawK)) :
    (scanRetainedIds retained vs).val=vs.filter retained := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
      simp only [scanRetainedIds,Comp.bind_val',Comp.emit_val,ih]
      cases h:retained v <;> simp [h]

theorem scanRetainedIds_cost {rawK : ℕ} (retained : Fin rawK→Bool) (vs : List (Fin rawK)) :
    (scanRetainedIds retained vs).cost≤3*vs.length := by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
      simp only [scanRetainedIds,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.bind_val']
      cases h:retained v <;> simp only [h,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,Comp.emit_cost,List.length_cons] <;> omega

structure RetainedPacking {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) where
  marks : ComputedTerminalMarks F terminal
  vertices : List (Fin rawK)
  vertices_eq : vertices=(List.finRange rawK).filter marks.retained
  packed : PackedVertexData vertices

theorem RetainedPacking.nodup {rawK states : ℕ} {F : RootedForest rawK}
    {terminal : Fin states→Fin rawK} (data : RetainedPacking F terminal) : data.vertices.Nodup := by
  rw [data.vertices_eq]
  exact (List.nodup_finRange _).filter _

noncomputable def buildRetainedPacking {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) : Comp (RetainedPacking F terminal) :=
  Comp.bind (buildComputedTerminalMarks F terminal) fun marks=>
    let scanned:=scanRetainedIds marks.retained (List.finRange rawK)
    Comp.bind (⟨⟨scanned.val,scanRetainedIds_val marks.retained _⟩,scanned.trace⟩ :
      Comp {ids : List (Fin rawK) // ids=(List.finRange rawK).filter marks.retained}) fun ids=>
      have hn : ids.val.Nodup := by rw [ids.property];exact (List.nodup_finRange _).filter _
      Comp.bind (packVertices ids.val hn) fun packed=>
        Comp.pure ⟨marks,ids.val,ids.property,packed⟩

theorem buildRetainedPacking_cost {rawK states : ℕ} (F : RootedForest rawK)
    (terminal : Fin states→Fin rawK) : (buildRetainedPacking F terminal).cost≤48*rawK+2*states+1 := by
  let marks:=(buildComputedTerminalMarks F terminal).val
  let scanned:=scanRetainedIds marks.retained (List.finRange rawK)
  have hn : scanned.val.Nodup:=by rw [scanRetainedIds_val];exact (List.nodup_finRange _).filter _
  have hl : scanned.val.length≤rawK:=by
    rw [scanRetainedIds_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=rawK))
  have hm:=buildComputedTerminalMarks_cost F terminal
  have hs:=scanRetainedIds_cost marks.retained (List.finRange rawK)
  have hp:=packVertices_cost scanned.val hn
  simp only [List.length_finRange] at hs
  unfold buildRetainedPacking
  simp only [Comp.bind_cost',Comp.pure_cost]
  change (buildComputedTerminalMarks F terminal).cost+
    (scanned.cost+((packVertices scanned.val hn).cost+0))≤_
  change scanned.cost≤3*rawK at hs
  omega

namespace RetainedPacking
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  (data : RetainedPacking F terminal)

def size : ℕ:=data.packed.inverse.size

def embed (i : Fin data.size) : Fin rawK:=data.packed.inverse[i.val]

theorem embed_retained (i : Fin data.size) : data.marks.retained (data.embed i)=true := by
  have hm:=data.packed.inverse_mem i
  have hm' := (congrArg (fun ids : List (Fin rawK)=>data.embed i∈ids) data.vertices_eq).mp hm
  exact (List.mem_filter.mp hm').2

theorem embed_injective : Function.Injective data.embed := by
  intro i j he
  let equiv:=data.packed.equivSubtype data.nodup
  have hh : equiv.symm i=equiv.symm j:=Subtype.ext he
  exact equiv.symm.injective hh

def identifier (v : Fin rawK) (hv : data.marks.retained v=true) : Fin data.size :=
  data.packed.identifier v (by rw [data.vertices_eq];exact List.mem_filter.mpr ⟨List.mem_finRange _,hv⟩)

theorem embed_identifier (v : Fin rawK) (hv : data.marks.retained v=true) :
    data.embed (data.identifier v hv)=v := data.packed.inverse_lookup v _

theorem terminal_retained (s : Fin states) : data.marks.retained (terminal s)=true := by
  rw [data.marks.retained_eq]
  exact terminal_kept F data.marks.terminalFlags (terminal s)
    ((data.marks.terminalFlags_eq _).mpr ⟨s,rfl⟩)

def terminalLeaf (s : Fin states) : Fin data.size:=data.identifier (terminal s) (data.terminal_retained s)

theorem embed_terminalLeaf (s : Fin states) : data.embed (data.terminalLeaf s)=terminal s :=
  data.embed_identifier _ _

theorem terminalLeaf_injective (hinj : Function.Injective terminal) : Function.Injective data.terminalLeaf := by
  intro s t he
  apply hinj
  rw [←data.embed_terminalLeaf s,←data.embed_terminalLeaf t,he]

theorem size_le_raw : data.size≤rawK := by
  change data.packed.inverse.size≤rawK
  have hn:=data.nodup.length_le_card
  have he:=congrArg List.length data.packed.inverse_eq
  simpa only [Array.length_toList,Fintype.card_fin,←he] using hn
end RetainedPacking
end SSSP.Primitives.TerminalForestPruning
