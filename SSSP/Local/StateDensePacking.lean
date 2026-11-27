import SSSP.Local.StatePackingConstruction
import SSSP.Primitives.PackedVertexEquiv

/-! Dense state identifiers backed by the actual packed forward/inverse arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure DenseStatePacking where
  copies : StateCopyEnumeration P
  arrays : PackedVertexData copies.ids
  index : StateVertex P ≃ Fin arrays.inverse.size
  index_eq : index = (stateRawIdentifierEquiv P copies).trans (arrays.equivSubtype copies.nodup)

noncomputable def buildDenseStatePacking
    (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v=P.coord v)
    (shell : Fin G.n → ℕ) (hs : ∀v,shell v=P.nativeShell v) : Comp (DenseStatePacking P) :=
  let copies := enumerateStateCopies P coordinate hc shell hs
  let arrays := packVertices copies.val.ids copies.val.nodup
  ⟨{
    copies := copies.val
    arrays := arrays.val
    index := (stateRawIdentifierEquiv P copies.val).trans (arrays.val.equivSubtype copies.val.nodup)
    index_eq := rfl
  },copies.trace++arrays.trace⟩

 theorem buildDenseStatePacking_cost
    (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v=P.coord v)
    (shell : Fin G.n → ℕ) (hs : ∀v,shell v=P.nativeShell v) :
    (buildDenseStatePacking P coordinate hc shell hs).cost ≤ 60*G.n := by
  have hcst := enumerateStateCopies_cost P coordinate hc shell hs
  have hlen : (enumerateStateCopies P coordinate hc shell hs).val.ids.length ≤ G.n*4 := by
    change (scanRawStateCopies coordinate shell (List.finRange (G.n*4))).val.length ≤ _
    rw [scanRawStateCopies_val]
    simpa only [List.length_finRange] using
      List.length_filter_le (fun raw => (testRawStateCopy coordinate shell raw).val) (List.finRange (G.n*4))
  simp only [buildDenseStatePacking,Comp.cost,List.length_append]
  change (enumerateStateCopies P coordinate hc shell hs).cost +
    (packVertices _ _).cost ≤ _
  rw [packVertices_cost]
  omega

end SSSP.Local
