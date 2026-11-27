import SSSP.Primitives.RegisterPackedDyadicSplit
import SSSP.Primitives.SFMPackedComponentParameters
import SSSP.Primitives.SFMPackedWordOps
import SSSP.Primitives.RetainedBlockRouting

/-! Actual packed-component routing for a split. The block/start/root come
from retained scalar columns; the endpoint uses a counted addition/minimum.
Division and multiplication below occur only in safety/geometry proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def splitSFMPacked {capacity slots k : ℕ} {live cacheLive : List (ScalarSpan capacity)}
    {before : ScalarArena capacity}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters)
    (table : RetainedBlockRouting slots parameters.width before cacheLive)
    (sizeWord : ℕ) (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (rootGeometry : ∀ q : Fin slots,q.val*parameters.width < slots →
      state.layout.routing.CompleteTree ⟨(roots.view q).val,by rw [nodes_eq];exact (roots.view q).isLt⟩
        (q.val*parameters.width) parameters.height)
    (position : Fin slots) : Comp (Option (RegisterDyadicState capacity slots k live)) :=
  (Comp.invoke fun _=>table.read position).bindCertified fun row hrow=>
    have description : row=(position.val/parameters.width,position.val%parameters.width,
        (position.val/parameters.width)*parameters.width) := hrow.trans (table.read_val position)
    have blockBound : row.1 < slots := by
      have bounded := Nat.div_le_self position.val parameters.width
      rw [description]
      exact lt_of_le_of_lt bounded position.isLt
    let q : Fin slots := ⟨row.1,blockBound⟩
    have active : q.val*parameters.width < slots := by
      have bounded := Nat.div_mul_le_self position.val parameters.width
      change row.1*parameters.width < slots
      rw [description]
      exact lt_of_le_of_lt bounded position.isLt
    (Comp.invoke fun _=>roots.read q).bindCertified fun loaded hloaded=>
      let root : Fin state.layout.nodes := ⟨loaded.val,by rw [nodes_eq];exact loaded.isLt⟩
      have rootEq : root=⟨(roots.view q).val,by rw [nodes_eq];exact (roots.view q).isLt⟩ := by
        apply Fin.ext
        exact congrArg (fun x : Fin (4*slots)=>x.val) (hloaded.trans (SFMHandleColumn.read_val roots q))
      have baseEq : row.2.2=q.val*parameters.width := by
        change row.2.2=row.1*parameters.width
        rw [description]
      have tree : state.layout.routing.CompleteTree root row.2.2 parameters.height := by
        rw [rootEq,baseEq]
        exact rootGeometry q active
      (Comp.wordAdd row.2.2 parameters.width).bindCertified fun after hafter=>
      Comp.bind (packedWordMin after sizeWord) fun high=>
        Comp.invoke fun _=>state.splitRegisteredWithin position root parameters.fuel tree parameters.fuel_eq row.2.2 high

theorem splitSFMPacked_cost {capacity slots k : ℕ} {live cacheLive : List (ScalarSpan capacity)}
    {before : ScalarArena capacity}
    (state : RegisterDyadicState capacity slots k live)
    (roots : SFMHandleColumn capacity slots (4*slots) live)
    (parameters : SFMPackedComponentParameters)
    (table : RetainedBlockRouting slots parameters.width before cacheLive)
    (sizeWord : ℕ) (size_eq : sizeWord=slots) (nodes_eq : state.layout.nodes=4*slots)
    (rootGeometry : ∀ q : Fin slots,q.val*parameters.width < slots →
      state.layout.routing.CompleteTree ⟨(roots.view q).val,by rw [nodes_eq];exact (roots.view q).isLt⟩
        (q.val*parameters.width) parameters.height)
    (position : Fin slots) :
    let q : Fin slots := ⟨position.val/parameters.width,
      lt_of_le_of_lt (Nat.div_le_self position.val parameters.width) position.isLt⟩
    let root : Fin state.layout.nodes := ⟨(roots.view q).val,by rw [nodes_eq];exact (roots.view q).isLt⟩
    let tree := rootGeometry q (lt_of_le_of_lt (Nat.div_mul_le_self position.val parameters.width) position.isLt)
    (splitSFMPacked state roots parameters table sizeWord size_eq nodes_eq rootGeometry position).cost=
      23+(state.splitRegisteredWithin position root parameters.fuel tree parameters.fuel_eq
        (q.val*parameters.width) (min (q.val*parameters.width+parameters.width) sizeWord)).cost := by
  simp only [splitSFMPacked,Comp.bindCertified_cost,Comp.bindCertified_val,Comp.bind_cost',
    Comp.bind_val',Comp.invoke_cost,Comp.invoke_val,RetainedBlockRouting.read_cost,RetainedBlockRouting.read_val,
    SFMHandleColumn.read_cost,SFMHandleColumn.read_val,Comp.wordAdd_cost,Comp.wordAdd_val,
    packedWordMin_cost,packedWordMin_val]
  omega

end SSSP.Primitives
