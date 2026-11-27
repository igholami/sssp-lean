import SSSP.Primitives.PreparedMST
import SSSP.Local.OwnerDecomposition

/-! Retain the actual incidence-array constructor when preparing a positive
atom graph. Graph equality transports correctness certificates only. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Local

private theorem posGraph_ext {G H : PosGraph} (h : G.toMultigraph = H.toMultigraph) : G = H := by
  cases G
  cases H
  cases h
  rfl

noncomputable def preparePosGraph (G : PosGraph)
    (hcanonical : ∀v,G.adj v = (List.finRange G.m).filter
      (fun e => decide (G.u e = v ∨ G.v e = v))) : Comp {H : PosGraph // H = G} := by
  let run := prepareAdjacency G.toMultigraph hcanonical
  let actual : PosGraph := {
    toMultigraph := run.val.val
    n_pos := by rw [run.val.property];exact G.n_pos
    connected := by rw [run.val.property];exact G.connected
    w_pos := by rw [run.val.property];exact G.w_pos }
  exact ⟨⟨actual,posGraph_ext run.val.property⟩,run.trace⟩

@[simp] theorem preparePosGraph_val (G : PosGraph) (hcanonical) :
    (preparePosGraph G hcanonical).val = ⟨G,rfl⟩ :=
  Subtype.ext (preparePosGraph G hcanonical).val.property

 theorem preparePosGraph_cost (G : PosGraph) (hcanonical) :
    (preparePosGraph G hcanonical).cost ≤ G.n+7*G.m := by
  change (prepareAdjacency G.toMultigraph hcanonical).cost ≤ _
  rw [prepareAdjacency_cost]
  simpa only [List.length_finRange] using buildIncidences_cost G.u G.v (List.finRange G.m)

end SSSP.Primitives
