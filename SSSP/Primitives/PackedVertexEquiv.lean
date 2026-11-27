import SSSP.Primitives.PackedVertices

/-! The packing equivalence uses the stored inverse array in both inverse laws. -/
set_option autoImplicit false
namespace SSSP.Primitives.PackedVertexData

variable {n : ℕ} {vs : List (Fin n)}

theorem inverse_mem (data : PackedVertexData vs) (i : Fin data.inverse.size) :
    data.inverse[i.val] ∈ vs := by
  have hm : data.inverse[i.val] ∈ data.inverse.toList :=
    List.getElem_mem (by simpa using i.isLt)
  exact (congrArg (fun l : List (Fin n) => data.inverse[i.val] ∈ l) data.inverse_eq).mp hm

def equivSubtype (data : PackedVertexData vs) (hnd : vs.Nodup) :
    {v : Fin n // v ∈ vs} ≃ Fin data.inverse.size where
  toFun v := data.identifier v.val v.property
  invFun i := ⟨data.inverse[i.val],data.inverse_mem i⟩
  left_inv v := Subtype.ext (data.inverse_lookup v.val v.property)
  right_inv i := by
    apply Fin.ext
    have hlookup := data.inverse_lookup data.inverse[i.val] (data.inverse_mem i)
    have harray : data.inverse.toList.Nodup := by rw [data.inverse_eq];exact hnd
    have he : data.inverse.toList[(data.identifier data.inverse[i.val] (data.inverse_mem i)).val]'(by
          simpa using (data.identifier data.inverse[i.val] (data.inverse_mem i)).isLt) =
        data.inverse.toList[i.val]'(by simpa using i.isLt) := by
      simpa using hlookup
    exact harray.getElem_inj_iff.mp he

@[simp] theorem equivSubtype_apply (data : PackedVertexData vs) (hnd : vs.Nodup)
    (v : {v : Fin n // v ∈ vs}) :
    data.equivSubtype hnd v = data.identifier v.val v.property := rfl

@[simp] theorem equivSubtype_symm_val (data : PackedVertexData vs) (hnd : vs.Nodup)
    (i : Fin data.inverse.size) :
    ((data.equivSubtype hnd).symm i).val = data.inverse[i.val] := rfl

end SSSP.Primitives.PackedVertexData
