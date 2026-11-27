import SSSP.Primitives.PackedVertices
import SSSP.Primitives.DependentTable

/-! Reads and copies of the actual packed identifier array. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def readPackedVertex {n : ℕ} {vs : List (Fin n)}
    (data : PackedVertexData vs) (v : Fin n) (hv : v∈vs) :
    Comp {id : Fin data.inverse.size // id=data.identifier v hv} := by
  let lookup:=Comp.emit .arrayRead (data.index v)
  let branch:=Comp.emit .branch lookup.val
  have present : branch.val.isSome=true := Option.isSome_iff_ne_none.mpr (data.index_ne_none hv)
  let copied:=Comp.emit .wordAdd (branch.val.get present + 0)
  have hb : copied.val<data.inverse.size :=
    data.index_bound v copied.val (Option.some_get present).symm
  exact {val :=⟨⟨copied.val,hb⟩,rfl⟩,trace :=lookup.trace++branch.trace++copied.trace}

@[simp] theorem readPackedVertex_cost {n : ℕ} {vs : List (Fin n)}
    (data : PackedVertexData vs) (v : Fin n) (hv : v∈vs) :
    (readPackedVertex data v hv).cost=3 := rfl

noncomputable def readPackedOwner {n : ℕ} {vs : List (Fin n)}
    (data : PackedVertexData vs) (owner : Fin n → Fin n) (hm : ∀v,owner v∈vs)
    (v : Fin n) : Comp {id : Fin data.inverse.size // data.inverse[id.val]=owner v} := by
  let value:=Comp.emit .arrayRead (owner v)
  let run:=readPackedVertex data value.val (hm v)
  have he : data.inverse[run.val.val.val]=owner v := by
    exact (congrArg (fun i : Fin data.inverse.size => data.inverse[i.val]) run.val.property).trans
      (data.inverse_lookup (owner v) (hm v))
  exact {
    val := ⟨run.val.val,he⟩
    trace := value.trace ++ run.trace }

@[simp] theorem readPackedOwner_cost {n : ℕ} {vs : List (Fin n)}
    (data : PackedVertexData vs) (owner : Fin n → Fin n) (hm : ∀v,owner v∈vs)
    (v : Fin n) : (readPackedOwner data owner hm v).cost=4 := rfl

noncomputable def buildPackedOwners {n : ℕ} {vs : List (Fin n)}
    (data : PackedVertexData vs) (owner : Fin n → Fin n) (hm : ∀v,owner v∈vs) :
    Comp (∀v : Fin n,{id : Fin data.inverse.size // data.inverse[id.val]=owner v}) :=
  buildDependentTable (readPackedOwner data owner hm)

@[simp] theorem buildPackedOwners_cost {n : ℕ} {vs : List (Fin n)}
    (data : PackedVertexData vs) (owner : Fin n → Fin n) (hm : ∀v,owner v∈vs) :
    (buildPackedOwners data owner hm).cost=6*n := by
  rw [buildPackedOwners,buildDependentTable_cost]
  simp only [readPackedOwner_cost,List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul]
  omega

end SSSP.Primitives
