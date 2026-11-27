import SSSP.Primitives.TerminalForestExpansion
import SSSP.Primitives.ForestLeafExpansionLeaves

/-! Physical leaf shape of an implemented terminal expansion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {n k s : ℕ} {base : RootedForest n} {inner : RootedForest k}
    {baseHeight : Fin n→ℝ} {innerHeight : Fin k→ℝ}
    {terminal : Fin s→Fin k} {label : Fin s→Fin n}
    (out : TerminalForestExpansion base inner baseHeight innerHeight terminal label)
    (hroots : ∀u v,inner.parent u=none →inner.parent v=none →
      out.labels.owner u=out.labels.owner v →u=v)

include hroots in
 theorem TerminalForestExpansion.leaf_injective (hi : Function.Injective terminal) :
    Function.Injective out.leaf := by
  intro u v he
  apply hi
  apply ForestLeafExpansion.image_injective inner out.labels.owner hroots
  exact (out.leaf_eq u).symm.trans (he.trans (out.leaf_eq v))

include hroots in
 theorem TerminalForestExpansion.leaf_is_leaf
    (ha : ∀r q,base.parent q≠some (out.labels.owner r))
    (ht : ∀s u,inner.parent u≠some (terminal s)) (s : Fin s) :
    ∀u,out.forest.parent u≠some (out.leaf s) := by
  rw [out.forest_eq,out.leaf_eq]
  exact ForestLeafExpansion.image_is_leaf base inner out.labels.owner
    (fun v parent hp =>(out.labels.parent v parent hp).symm) hroots ha _ (ht s)

include hroots in
 theorem TerminalForestExpansion.result_terminal_injective (hi : Function.Injective terminal) :
    Function.Injective out.result.terminalLeaf :=
  out.result.terminalLeaf_injective (out.leaf_injective hroots hi)

include hroots in
 theorem TerminalForestExpansion.result_terminal_is_leaf
    (ha : ∀r q,base.parent q≠some (out.labels.owner r))
    (ht : ∀s u,inner.parent u≠some (terminal s)) (s : Fin s) :
    ∀u,out.result.forest.parent u≠some (out.result.terminalLeaf s) :=
  out.result.terminal_is_leaf
    (out.flattened.terminal_leaf_preserved (out.leaf_is_leaf hroots ha ht)) s

end SSSP.Primitives
