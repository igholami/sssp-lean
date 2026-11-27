import SSSP.Primitives.EdgeSearchNetwork
import SSSP.Primitives.ComponentFloodCore
import SSSP.Primitives.GraphComponentLabels

/-! Physical retained-edge connectivity supplies only the proof relation of the
actual adjacency network used by the shared traversal. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
namespace EdgeSearchNetwork
variable {G : Multigraph} {edges : List (Fin G.m)} (network : EdgeSearchNetwork G edges)

 def floodRelation : FloodRelation network.graph where
  related:=ReachableIn G edges.toFinset
  refl:=reachableIn_refl _
  symm:=reachableIn_symm
  trans:=reachableIn_trans
  arc:=by
    intro u v h
    obtain ⟨e,he,hstep⟩ := (network.adj_mem u v).mp h
    exact reachableIn_of_edge (List.mem_toFinset.mpr he) hstep
  closed:=by
    intro labels hclosed u v c hu hreach
    obtain ⟨walk,huses⟩ := hreach
    have propagate : ∀{x y : Fin G.n} (p : G.Walk x y),WalkUsesOnly edges.toFinset p →
        labels x=some c → labels y=some c := by
      intro x y p
      induction p with
      | nil=>intro hp hx;exact hx
      | @cons x y z e hstep rest ih=>
        intro hp hx
        have hy : labels y=some c := hclosed x c hx y
          ((network.adj_mem x y).mpr ⟨e,List.mem_toFinset.mp hp.1,hstep⟩)
        exact ih hp.2 hy
    exact propagate walk huses hu
end EdgeSearchNetwork
end SSSP.Primitives
