import SSSP.Local.RetainedCorridorAdvanceGeometry
import SSSP.Local.OwnerCorridorConstruction

/-! The median is a deepest common ancestor, and the actual parent step
preserves this erased invariant until the endpoint cursors meet. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

def CorridorLowest {n : ℕ} (F : RootedTree n) (a x y : Fin n) : Prop :=
  ∀z,F.IsAncestor z x→F.IsAncestor z y→F.depth z≤F.depth a

 theorem corridorLowest_of_path {G : PosGraph} (T : SpanningTree G.toMultigraph) (root a x y : Fin G.n)
    (onPath : a∈(treePath T x y).support) : CorridorLowest (rootedOfTree T root) a x y :=by
  intro z zx zy
  rcases treePath_mem_support_of_append T x z y a onPath with first|second
  · exact (treePath_ancestor_interval G T root z x a zx first).1.1
  · have reverse : a∈(treePath T y z).support :=by
      rw [←treePath_reverse T z y,walk_support_reverse_mem]
      exact second
    exact (treePath_ancestor_interval G T root z y a zy reverse).1.1

 theorem corridorLowest_meeting {n : ℕ} (F : RootedTree n) (a x : Fin n)
    (ancestor : F.IsAncestor a x) (lowest : CorridorLowest F a x x) : a=x :=by
  have lower:=ancestor.1
  have upper:=lowest x (F.isAncestor_refl x) (F.isAncestor_refl x)
  exact F.isAncestor_of_eq_depth ancestor (F.isAncestor_refl x) (Nat.le_antisymm lower upper)

 theorem advanceCorridorMaximum_lowest {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ}
    {live : List (ScalarSpan capacity)} (input : RetainedMSTSelectionInput G T root capacity live)
    (x y : Fin G.n) (best : CorridorCandidate G) (different : x≠y) (a : Fin G.n)
    (lowest : CorridorLowest (rootedOfTree T root) a x y) :
    CorridorLowest (rootedOfTree T root) a (advanceCorridorMaximum input x y best different).val.left
      (advanceCorridorMaximum input x y best different).val.right :=by
  intro z zx zy
  rcases advanceCorridorMaximum_parents input x y best different with ⟨parent,fixed,order⟩|⟨parent,fixed,order⟩
  · apply lowest z
    · exact (rootedOfTree T root).isAncestor_trans zx ((rootedOfTree T root).isAncestor_parent parent)
    · rw [fixed] at zy;exact zy
  · apply lowest z
    · rw [fixed] at zx;exact zx
    · exact (rootedOfTree T root).isAncestor_trans zy ((rootedOfTree T root).isAncestor_parent parent)

end SSSP.Local
