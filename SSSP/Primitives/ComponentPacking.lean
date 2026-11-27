import SSSP.Primitives.PackedVertices
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure ComponentPackingState (n : ℕ) where
 inverses : List (Fin n × Array (Fin n))
 index : Fin n → Option ℕ

def packComponentLists {n : ℕ} (vertices : Fin n → List (Fin n)) :
 List (Fin n) → (Fin n → Option ℕ) → Comp (ComponentPackingState n)
 | [],index => Comp.pure ⟨[],index⟩
 | c::cs,index => Comp.bind (packComponentLists vertices cs index) fun tail =>
   Comp.bind (packVerticesInto (vertices c) tail.index) fun current =>
   Comp.emit .arrayWrite ⟨(c,current.inverse)::tail.inverses,current.index⟩

theorem packComponentLists_catalog {n : ℕ} (vertices : Fin n → List (Fin n))
 (cs : List (Fin n)) (index : Fin n → Option ℕ) :
 (packComponentLists vertices cs index).val.inverses.map Prod.fst = cs := by
 induction cs with
 | nil => rfl
 | cons c cs ih => simp [packComponentLists,Comp.bind_val',Comp.emit_val,ih]

theorem packComponentLists_inverse {n : ℕ} (vertices : Fin n → List (Fin n))
 (cs : List (Fin n)) (index : Fin n → Option ℕ) :
 ∀c arr,(c,arr)∈(packComponentLists vertices cs index).val.inverses → arr.toList=vertices c := by
 induction cs with
 | nil => simp [packComponentLists]
 | cons c cs ih =>
   intro d arr hh
   change (d,arr)∈(c,(packVerticesInto (vertices c) (packComponentLists vertices cs index).val.index).val.inverse)::
     (packComponentLists vertices cs index).val.inverses at hh
   rcases List.mem_cons.mp hh with h | h
   · cases h
     exact packVerticesInto_inverse _ _
   · exact ih d arr h

theorem packComponentLists_index {n : ℕ} (key : Fin n → Fin n)
 (vertices : Fin n → List (Fin n)) (hmem : ∀c v,v∈vertices c ↔ key v=c)
 (hnd : ∀c,(vertices c).Nodup) (cs : List (Fin n)) (index : Fin n → Option ℕ)
 (v : Fin n) (hv : key v∈cs) :
 (packComponentLists vertices cs index).val.index v = vertexPosition 0 (vertices (key v)) v := by
 induction cs with
 | nil => simp at hv
 | cons c cs ih =>
   change (packVerticesInto (vertices c) (packComponentLists vertices cs index).val.index).val.index v = _
   by_cases he : key v=c
   · rw [he,packVerticesInto_index _ _ (hnd c)]
     have hp : vertexPosition 0 (vertices c) v ≠ none := by
       intro h; exact (vertexPosition_eq_none_iff _ _ _).mp h ((hmem c v).mpr he)
     cases hh : vertexPosition 0 (vertices c) v with
     | none => exact False.elim (hp hh)
     | some k => rfl
   · rw [packVerticesInto_untouched _ _ (hnd c) v (fun hm=>he ((hmem c v).mp hm))]
     exact ih (List.mem_of_ne_of_mem he hv)

theorem packComponentLists_cost {n : ℕ} (vertices : Fin n → List (Fin n))
 (cs : List (Fin n)) (index : Fin n → Option ℕ) :
 (packComponentLists vertices cs index).cost = cs.length + 4*(cs.map (fun c=>(vertices c).length)).sum := by
 induction cs with
 | nil => simp [packComponentLists]
 | cons c cs ih =>
   simp only [packComponentLists,Comp.bind_cost',Comp.emit_cost,packVerticesInto_cost,ih,
     List.length_cons,List.map_cons,List.sum_cons]
   omega
end SSSP.Primitives
