import SSSP.Primitives.PackedVertexEquiv
import SSSP.Primitives.BucketConstruction

/-! Pack all part-local vertex identifiers using one shared forward table.
Initialization is paid once for the vertex universe, not once per part. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure PartitionPackingState (n k : ℕ) where
  inverse : Fin k → Array (Fin n)
  index : Fin n → Option ℕ

noncomputable def packPartitionLists {n k : ℕ} (vertices : Fin k → List (Fin n)) :
    List (Fin k) → PartitionPackingState n k → Comp (PartitionPackingState n k)
  | [],state => Comp.pure state
  | p :: rest,state =>
      Comp.bind (packPartitionLists vertices rest state) fun tail =>
      Comp.bind (Comp.emit .arrayRead (vertices p)) fun members =>
      Comp.bind (packVerticesInto members tail.index) fun packed =>
        Comp.emit .arrayWrite ⟨Function.update tail.inverse p packed.inverse,packed.index⟩

 theorem packPartitionLists_inverse {n k : ℕ} (vertices : Fin k → List (Fin n))
    (parts : List (Fin k)) (state : PartitionPackingState n k) (p : Fin k) :
    (packPartitionLists vertices parts state).val.inverse p =
      if p ∈ parts then (vertices p).toArray else state.inverse p := by
  induction parts with
  | nil => simp [packPartitionLists]
  | cons q rest ih =>
      simp only [packPartitionLists,Comp.bind_val',Comp.emit_val]
      by_cases hpq : p = q
      · subst q
        rw [Function.update_self]
        have hi := packVerticesInto_inverse (vertices p)
          (packPartitionLists vertices rest state).val.index
        have he := congrArg List.toArray hi
        simpa only [Array.toArray_toList,List.mem_cons_self,↓reduceIte] using he
      · rw [Function.update_of_ne hpq,ih]
        simp only [List.mem_cons,hpq,false_or]

 theorem packPartitionLists_index {n k : ℕ} (part : Fin n → Fin k)
    (vertices : Fin k → List (Fin n)) (hmem : ∀p v,v ∈ vertices p ↔ part v = p)
    (hnd : ∀p,(vertices p).Nodup) (parts : List (Fin k))
    (state : PartitionPackingState n k) (v : Fin n) (hv : part v ∈ parts) :
    (packPartitionLists vertices parts state).val.index v = vertexPosition 0 (vertices (part v)) v := by
  induction parts with
  | nil => simp at hv
  | cons p rest ih =>
      change (packVerticesInto (vertices p) (packPartitionLists vertices rest state).val.index).val.index v = _
      by_cases hp : part v = p
      · rw [hp,packVerticesInto_index _ _ (hnd p)]
        have hpos : vertexPosition 0 (vertices p) v ≠ none := by
          intro he
          exact (vertexPosition_eq_none_iff _ _ _).mp he ((hmem p v).mpr hp)
        cases he : vertexPosition 0 (vertices p) v with
        | none => exact False.elim (hpos he)
        | some i => rfl
      · rw [packVerticesInto_untouched _ _ (hnd p) v (fun hm => hp ((hmem p v).mp hm))]
        exact ih (List.mem_of_ne_of_mem hp hv)

 theorem packPartitionLists_cost {n k : ℕ} (vertices : Fin k → List (Fin n))
    (parts : List (Fin k)) (state : PartitionPackingState n k) :
    (packPartitionLists vertices parts state).cost =
      2*parts.length+4*(parts.map (fun p => (vertices p).length)).sum := by
  induction parts with
  | nil => rfl
  | cons p rest ih =>
      simp only [packPartitionLists,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        packVerticesInto_cost,ih,List.length_cons,List.map_cons,List.sum_cons]
      omega

structure PartitionVertexPacking {n k : ℕ} (part : Fin n → Fin k)
    (vertices : Fin k → List (Fin n)) where
  inverse : Fin k → Array (Fin n)
  index : Fin n → Option ℕ
  inverse_eq : ∀p,(inverse p).toList = vertices p
  index_eq : ∀v,index v = vertexPosition 0 (vertices (part v)) v

noncomputable def buildPartitionVertexPacking {n k : ℕ} (part : Fin n → Fin k)
    (vertices : Fin k → List (Fin n)) (hmem : ∀p v,v ∈ vertices p ↔ part v = p)
    (hnd : ∀p,(vertices p).Nodup) : Comp (PartitionVertexPacking part vertices) :=
  let initial : Comp (PartitionPackingState n k) :=
    Comp.emitN .arrayWrite (n+k) ⟨fun _ => #[],fun _ => none⟩
  let run := packPartitionLists vertices (List.finRange k) initial.val
  { val := {
      inverse := run.val.inverse
      index := run.val.index
      inverse_eq := fun p => by
        rw [packPartitionLists_inverse]
        simp only [List.mem_finRange,↓reduceIte,List.toList_toArray]
      index_eq := fun v => packPartitionLists_index part vertices hmem hnd _ _ v (List.mem_finRange _) }
    trace := initial.trace++run.trace }

 theorem buildPartitionVertexPacking_cost {n k : ℕ} (part : Fin n → Fin k)
    (vertices : Fin k → List (Fin n)) (hmem : ∀p v,v ∈ vertices p ↔ part v = p)
    (hnd : ∀p,(vertices p).Nodup) :
    (buildPartitionVertexPacking part vertices hmem hnd).cost =
      n+3*k+4*((List.finRange k).map (fun p => (vertices p).length)).sum := by
  unfold buildPartitionVertexPacking
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change n+k+(packPartitionLists vertices (List.finRange k) _).cost = _
  rw [packPartitionLists_cost,List.length_finRange]
  omega

namespace PartitionVertexPacking
variable {n k : ℕ} {part : Fin n → Fin k} {vertices : Fin k → List (Fin n)}
    (packing : PartitionVertexPacking part vertices)
    (hmem : ∀p v,v ∈ vertices p ↔ part v = p)

/-- A part view reads the shared local-index cache; the membership test prevents
indices of other parts from being interpreted in this inverse array. -/
noncomputable def partData (p : Fin k) : PackedVertexData (vertices p) where
  inverse := packing.inverse p
  inverse_eq := packing.inverse_eq p
  index := fun v => if part v = p then packing.index v else none
  index_eq := by
    intro v
    by_cases hp : part v = p
    · simp only [hp,↓reduceIte,packing.index_eq]
    · rw [if_neg hp,(vertexPosition_eq_none_iff _ _ _).mpr (fun hv => hp ((hmem p v).mp hv))]
  index_bound := by
    intro v i hi
    have hp : part v = p := by
      by_contra hp
      simp only [hp,↓reduceIte,reduceCtorEq] at hi
    simp only [hp,↓reduceIte,packing.index_eq] at hi
    have hb := (vertexPosition_bounds (vertices p) 0 v i hi).2
    have hs := congrArg List.length (packing.inverse_eq p)
    simp only [Array.length_toList] at hs
    omega
end PartitionVertexPacking
end SSSP.Primitives
