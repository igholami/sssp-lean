import SSSP.Auxiliary.AuxInterownerPacking
import SSSP.Primitives.PackedVertices
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ} (D : OwnerDecomp G T b)

def collectPivotVertices (flags : Fin G.n→Bool) : List (Fin G.n)→Comp (List (Fin G.n))
  | [] => Comp.pure []
  | v::vs => Comp.bind (Comp.emit .arrayRead (flags v)) fun keep =>
    Comp.bind (Comp.emit .branch keep) fun keep =>
    Comp.bind (collectPivotVertices flags vs) fun tail =>
      if keep then Comp.emit .arrayWrite (v::tail) else Comp.pure tail
@[simp] theorem collectPivotVertices_val (flags : Fin G.n→Bool) (vs : List (Fin G.n)) :
    (collectPivotVertices flags vs).val=vs.filter flags := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [collectPivotVertices,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]; cases flags v <;> rfl

theorem collectPivotVertices_cost (flags : Fin G.n→Bool) (vs : List (Fin G.n)) :
    (collectPivotVertices flags vs).cost≤3*vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [collectPivotVertices,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    cases flags v <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost] <;> omega

structure ProjectedPivotPacking where
  vertices : List (Fin G.n)
  vertices_eq : vertices=pivotList D
  packed : PackedVertexData vertices

noncomputable def buildProjectedPivotPacking (flags : Fin G.n→Bool)
    (hf : ∀v,flags v=true ↔ v∈D.A) : Comp (ProjectedPivotPacking D) := by
  let listed := collectPivotVertices flags (List.finRange G.n)
  have hl : listed.val=pivotList D := by
    rw [collectPivotVertices_val]
    unfold pivotList
    apply List.filter_congr
    intro v hv
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hf v)
  let packed := packVertices listed.val (by rw [hl]; exact pivotList_nodup D)
  exact {val := ⟨listed.val,hl,packed.val⟩,trace := listed.trace++packed.trace}

theorem buildProjectedPivotPacking_cost (flags : Fin G.n→Bool)
    (hf : ∀v,flags v=true ↔ v∈D.A) : (buildProjectedPivotPacking D flags hf).cost≤9*G.n := by
  have hl := collectPivotVertices_cost flags (List.finRange G.n)
  have hn : (collectPivotVertices flags (List.finRange G.n)).val.length≤G.n := by
    rw [collectPivotVertices_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
  simp only [List.length_finRange] at hl
  simp only [buildProjectedPivotPacking,Comp.cost,List.length_append]
  change (collectPivotVertices flags (List.finRange G.n)).cost + (packVertices _ _).cost≤_
  rw [packVertices_cost]
  omega

namespace ProjectedPivotPacking
variable {D} (data : ProjectedPivotPacking D)
theorem size_eq : data.packed.inverse.size=D.A.card := by
  have h := congrArg List.length data.packed.inverse_eq
  calc
    data.packed.inverse.size = data.vertices.length := by simpa only [Array.length_toList] using h
    _ = D.A.card := by rw [data.vertices_eq,pivotList_length]

noncomputable def identifier (v : Fin G.n) (hv : v∈D.A) : Fin D.A.card :=
  let i := data.packed.identifier v (by rw [data.vertices_eq]; exact (mem_pivotList_iff D v).mpr hv)
  ⟨i.val,by rw [←data.size_eq];exact i.isLt⟩

theorem identifier_eq (v : Fin G.n) (hv : v∈D.A) : data.identifier v hv=pivotIdx D v hv := by
  apply pivotVert_inj D
  rw [pivotVert_pivotIdx]
  have h := data.packed.inverse_lookup v (by rw [data.vertices_eq];exact (mem_pivotList_iff D v).mpr hv)
  have hl := data.packed.inverse_eq.trans data.vertices_eq
  change (pivotList D)[(data.identifier v hv).val]'_=v
  have hh := congrArg (fun xs : List (Fin G.n) => xs[(data.identifier v hv).val]?) hl
  have hi : (data.identifier v hv).val < data.packed.inverse.size := by
    rw [data.size_eq]
    exact (data.identifier v hv).isLt
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi] at hh
  change data.packed.inverse[(data.identifier v hv).val] = v at h
  rw [h,List.getElem?_eq_getElem (by rw [pivotList_length];exact (data.identifier v hv).isLt)] at hh
  exact (Option.some.inj hh).symm
end ProjectedPivotPacking
end SSSP.Auxiliary
