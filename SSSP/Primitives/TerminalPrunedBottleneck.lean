import SSSP.Primitives.TerminalForestPruningConstruction
import SSSP.Primitives.KruskalThresholdStep

/-! Readonly height copying and exact packed LCA transport preserve every
terminal bottleneck of the returned pruned forest. -/
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  {rawHeight : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal rawHeight)

 theorem bottleneck (s t : Fin states) :
    forestBottleneckValue data.forest data.height data.terminalLeaf s t=
      forestBottleneckValue F rawHeight terminal s t := by
  have hlca := data.lca_raw s t
  unfold forestBottleneckValue
  cases he : data.forest.lca (data.terminalLeaf s) (data.terminalLeaf t) with
  | none=>
    have hr : F.lca (terminal s) (terminal t)=none := by simpa only [he,Option.map_none] using hlca.symm
    rw [hr]
  | some p=>
    have hr : F.lca (terminal s) (terminal t)=some (data.embed p) := by
      simpa only [he,Option.map_some] using hlca.symm
    rw [hr]
    change (data.height p:WithTop ℝ)=(rawHeight (data.embed p):WithTop ℝ)
    rw [data.height_eq p]
end SSSP.Primitives.TerminalForestPruning.TerminalPrunedForest
