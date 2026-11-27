import SSSP.Evaluation.Hierarchy
import SSSP.Primitives.PartitionVertexPacking
import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.DependentTableValues
import SSSP.Primitives.EulerTourConstruction

/-! Atom graph data read from actual partition member/arc lists and one shared
vertex packing. No canonical quotient numbering is used by these algorithms. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

structure PartitionAtomInput {phys : Multigraph} (D : StateGraph phys) (k : ℕ) where
  part : Fin D.N → Fin k
  part_surj : Function.Surjective part
  vertices : Fin k → List (Fin D.N)
  arcs : Fin k → List (Fin D.M)
  vertices_mem : ∀p v,v∈vertices p ↔ part v=p
  vertices_nodup : ∀p,(vertices p).Nodup
  arcs_sound : ∀p e,e∈arcs p → part (D.src e)=p ∧ part (D.dst e)=p ∧ D.src e≠D.dst e
  packing : PartitionVertexPacking part vertices

namespace PartitionAtomInput
variable {phys : Multigraph} {D : StateGraph phys} {k : ℕ} (input : PartitionAtomInput D k)

noncomputable def vertexData (p : Fin k) := input.packing.partData input.vertices_mem p

noncomputable def identifier (p : Fin k) (v : Fin D.N) (hv : input.part v=p) :
    Fin (input.packing.inverse p).size :=
  (input.vertexData p).identifier v ((input.vertices_mem p v).mpr hv)

theorem identifier_index (p : Fin k) (v : Fin D.N) (hv : input.part v=p) :
    input.packing.index v=some (input.identifier p v hv).val := by
  have h := (input.vertexData p).identifier_eq v ((input.vertices_mem p v).mpr hv)
  change (if input.part v=p then input.packing.index v else none)=some (input.identifier p v hv).val at h
  simpa only [hv,↓reduceIte] using h

theorem identifier_inverse (p : Fin k) (v : Fin D.N) (hv : input.part v=p) :
    (input.packing.inverse p)[(input.identifier p v hv).val]=v :=
  (input.vertexData p).inverse_lookup v ((input.vertices_mem p v).mpr hv)

noncomputable def vertexEquiv (p : Fin k) :
    {v : Fin D.N //input.part v=p} ≃ Fin (input.packing.inverse p).size :=
  ({ toFun := fun v => ⟨v.val,(input.vertices_mem p v.val).mpr v.property⟩
     invFun := fun v => ⟨v.val,(input.vertices_mem p v.val).mp v.property⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } :
    {v : Fin D.N //input.part v=p} ≃ {v : Fin D.N //v∈input.vertices p}).trans
    ((input.vertexData p).equivSubtype (input.vertices_nodup p))

@[simp] theorem vertexEquiv_apply (p : Fin k) (v : {v : Fin D.N //input.part v=p}) :
    input.vertexEquiv p v=input.identifier p v.val v.property := rfl
@[simp] theorem vertexEquiv_symm_val (p : Fin k) (v : Fin (input.packing.inverse p).size) :
    ((input.vertexEquiv p).symm v).val=(input.packing.inverse p)[v.val] := rfl

noncomputable def readIdentifier (p : Fin k) (v : Fin D.N) (hv : input.part v=p) :
    Comp (Fin (input.packing.inverse p).size) := by
  let index := Comp.emit .arrayRead (input.packing.index v)
  let branch := Comp.emit .branch index.val
  let run : Comp (Fin (input.packing.inverse p).size) := match hi : branch.val with
    | none => False.elim (by
        have h := input.identifier_index p v hv
        change input.packing.index v=none at hi
        rw [hi] at h
        cases h)
    | some i => Comp.pure ⟨i,by
        have h := input.identifier_index p v hv
        change input.packing.index v=some i at hi
        have he : i=(input.identifier p v hv).val := Option.some.inj (hi.symm.trans h)
        rw [he]
        exact (input.identifier p v hv).isLt⟩
  exact ⟨run.val,index.trace++branch.trace++run.trace⟩

@[simp] theorem readIdentifier_val (p : Fin k) (v : Fin D.N) (hv : input.part v=p) :
    (input.readIdentifier p v hv).val=input.identifier p v hv := by
  unfold readIdentifier
  simp only [Comp.emit_val]
  split
  · rename_i hi
    have h := input.identifier_index p v hv
    rw [hi] at h
    cases h
  · rename_i i hi
    apply Fin.ext
    exact Option.some.inj (hi.symm.trans (input.identifier_index p v hv))

@[simp] theorem readIdentifier_cost (p : Fin k) (v : Fin D.N) (hv : input.part v=p) :
    (input.readIdentifier p v hv).cost=2 := by
  unfold readIdentifier
  simp only [Comp.emit_val]
  split
  · rename_i hi
    have h := input.identifier_index p v hv
    rw [hi] at h
    cases h
  · simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Comp.pure]

noncomputable def readAtomFlag (p : Fin k) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (input.packing.inverse p).size) fun size =>
    Comp.bind (Comp.emit .wordCmp (decide (2≤size))) fun flag => Comp.emit .arrayWrite flag

@[simp] theorem readAtomFlag_val (p : Fin k) :
    (input.readAtomFlag p).val=decide (2≤(input.packing.inverse p).size) := rfl
@[simp] theorem readAtomFlag_cost (p : Fin k) : (input.readAtomFlag p).cost=3 := rfl

noncomputable def buildAtomFlags : Comp (Fin k → Bool) := buildDependentTable input.readAtomFlag

@[simp] theorem buildAtomFlags_val (p : Fin k) :
    input.buildAtomFlags.val p=decide (2≤(input.packing.inverse p).size) := by
  rw [buildAtomFlags,buildDependentTable_val,readAtomFlag_val]
@[simp] theorem buildAtomFlags_cost : input.buildAtomFlags.cost=5*k := by
  rw [buildAtomFlags,buildDependentTable_cost]
  simp only [readAtomFlag_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

structure ArcRow (n : ℕ) where
  source : Fin n
  target : Fin n
  weight : ℝ

noncomputable def arcSpec (p : Fin k) (e : Fin D.M) (he : e∈input.arcs p) :
    ArcRow (input.packing.inverse p).size :=
  ⟨input.identifier p (D.src e) (input.arcs_sound p e he).1,
   input.identifier p (D.dst e) (input.arcs_sound p e he).2.1,D.len e⟩

noncomputable def readArc (p : Fin k) (e : Fin D.M) (he : e∈input.arcs p) :
    Comp (ArcRow (input.packing.inverse p).size) :=
  let source := Comp.emit .arrayRead (D.src e)
  let target := Comp.emit .arrayRead (D.dst e)
  let weight := Comp.emit .arrayRead (D.len e)
  let sourceID := input.readIdentifier p source.val (input.arcs_sound p e he).1
  let targetID := input.readIdentifier p target.val (input.arcs_sound p e he).2.1
  let stored := Comp.emitN .arrayWrite 3 (⟨sourceID.val,targetID.val,weight.val⟩ : ArcRow _)
  ⟨stored.val,source.trace++target.trace++weight.trace++sourceID.trace++targetID.trace++stored.trace⟩

@[simp] theorem readArc_val (p : Fin k) (e : Fin D.M) (he : e∈input.arcs p) :
    (input.readArc p e he).val=input.arcSpec p e he := by
  simp only [readArc,Comp.emit_val,Comp.emitN_val,readIdentifier_val,arcSpec]
@[simp] theorem readArc_cost (p : Fin k) (e : Fin D.M) (he : e∈input.arcs p) :
    (input.readArc p e he).cost=10 := by
  unfold readArc
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,
    Comp.emitN,List.length_replicate]
  change 1+1+1+(input.readIdentifier p (D.src e) _).cost+
    (input.readIdentifier p (D.dst e) _).cost+3=10
  rw [readIdentifier_cost,readIdentifier_cost]

end PartitionAtomInput
end SSSP.Local
