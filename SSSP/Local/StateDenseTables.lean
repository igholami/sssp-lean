import SSSP.Local.StateDensePacking

/-! Materialize physical projections by reading and decoding the returned raw
inverse array of the actual dense packing. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

 def densePhysical (packing : DenseStatePacking P) (i : Fin packing.arrays.inverse.size) : Fin G.n :=
  ((rawStateEquiv G.n).symm packing.arrays.inverse[i.val]).1

 theorem densePhysical_eq (packing : DenseStatePacking P) (i : Fin packing.arrays.inverse.size) :
    densePhysical P packing i=P.statePhys (packing.index.symm i) := by
  rw [packing.index_eq]
  rfl

 def copyDensePhysical (packing : DenseStatePacking P) :
    List (Fin packing.arrays.inverse.size) → (Fin packing.arrays.inverse.size → Fin G.n) →
      Comp (Fin packing.arrays.inverse.size → Fin G.n)
  | [],out => Comp.pure out
  | i::rest,out =>
      let raw := Comp.emit .arrayRead packing.arrays.inverse[i.val]
      let decoded := Comp.emit .wordShift ((rawStateEquiv G.n).symm raw.val)
      let write := Comp.emit .arrayWrite (Function.update out i decoded.val.1)
      let tail := copyDensePhysical packing rest write.val
      ⟨tail.val,raw.trace++decoded.trace++write.trace++tail.trace⟩

 theorem copyDensePhysical_val (packing : DenseStatePacking P)
    (is : List (Fin packing.arrays.inverse.size))
    (out : Fin packing.arrays.inverse.size → Fin G.n) (i : Fin packing.arrays.inverse.size) :
    (copyDensePhysical P packing is out).val i=if i∈is then densePhysical P packing i else out i := by
  induction is generalizing out with
  | nil => simp [copyDensePhysical]
  | cons j rest ih =>
    simp only [copyDensePhysical,Comp.emit_val,ih]
    by_cases hm : i∈rest
    · simp [hm]
    · by_cases he : i=j
      · subst j; simp [hm,densePhysical,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

@[simp] theorem copyDensePhysical_cost (packing : DenseStatePacking P)
    (is : List (Fin packing.arrays.inverse.size)) (out : Fin packing.arrays.inverse.size → Fin G.n) :
    (copyDensePhysical P packing is out).cost=3*is.length := by
  induction is generalizing out with
  | nil => rfl
  | cons i rest ih =>
    simp only [copyDensePhysical,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    change 1+1+1+(copyDensePhysical P packing rest _).cost=3*(rest.length+1)
    rw [ih]
    omega

 def buildDensePhysical (packing : DenseStatePacking P) :
    Comp {physical : Fin packing.arrays.inverse.size → Fin G.n //
      ∀i,physical i=P.statePhys (packing.index.symm i)} :=
  let initial := Comp.emitN .arrayWrite packing.arrays.inverse.size (fun _=> (⟨0,G.n_pos⟩:Fin G.n))
  let run := copyDensePhysical P packing (List.finRange packing.arrays.inverse.size) initial.val
  ⟨⟨run.val,by
      intro i
      rw [copyDensePhysical_val]
      exact (if_pos (List.mem_finRange i)).trans (densePhysical_eq P packing i)⟩,initial.trace++run.trace⟩

 theorem buildDensePhysical_cost (packing : DenseStatePacking P) :
    (buildDensePhysical P packing).cost=4*packing.arrays.inverse.size := by
  simp only [buildDensePhysical,Comp.cost,List.length_append]
  change (Comp.emitN .arrayWrite _ _).cost+(copyDensePhysical P packing _ _).cost=_
  rw [Comp.emitN_cost,copyDensePhysical_cost,List.length_finRange]
  omega

end SSSP.Local
