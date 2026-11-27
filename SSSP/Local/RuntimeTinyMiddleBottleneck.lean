import SSSP.Local.RuntimeTinyMiddleExpansion
import SSSP.Primitives.TerminalExpansionBottleneckCases

/-! Exact terminal bottlenecks of the actual tiny/middle graft. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
    {hlarge : 2*(L G.n)^4<G.n} {representative : RuntimeTinyRepresentativeArray p prelude}
    {tiny : RuntimeTinyJoinForest p prelude} {middle : RuntimeMiddleJoinForest p prelude hlarge representative}
namespace RuntimeTinyMiddleExpansion
variable (out : RuntimeTinyMiddleExpansion tiny middle)

 theorem bottleneck_tiny (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (he : representative.val u=representative.val v) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v=
      forestBottleneckValue tiny.result.forest tiny.result.height tiny.result.terminalLeaf u v := by
  have hc : tiny.result.forest.sameComponent (out.tinyLeaves.val u) (out.tinyLeaves.val v) := by
    rw [out.tinyLeaves.property u,out.tinyLeaves.property v]
    exact (tiny.root_iff representative u v).mpr he
  have hh := out.expansion.bottleneck_inner
    (RuntimeTinyMiddleExpansion.root_owner_injective tiny middle out)
    (RuntimeTinyMiddleExpansion.attachment_leaf tiny middle out) hc
  have ht : out.tinyLeaves.val=tiny.result.terminalLeaf := funext out.tinyLeaves.property
  exact hh.trans (congrArg (fun leaves =>forestBottleneckValue tiny.result.forest tiny.result.height leaves u v) ht)

 theorem bottleneck_middle (u v : Fin computed.prepared.packing.arrays.inverse.size)
    (hne : representative.val u≠representative.val v) :
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v=
      forestBottleneckValue middle.result.forest middle.result.height middle.result.terminalLeaf u v := by
  have hd : tiny.result.forest.lca (out.tinyLeaves.val u) (out.tinyLeaves.val v)=none := by
    apply (tiny.result.forest.lca_eq_none_iff _ _).mpr
    rw [out.tinyLeaves.property u,out.tinyLeaves.property v]
    exact fun hc =>hne ((tiny.root_iff representative u v).mp hc)
  have hn : out.middleLeaves.val u≠out.middleLeaves.val v := by
    rw [out.middleLeaves.property u,out.middleLeaves.property v]
    exact fun he =>hne ((middle.terminal_eq_iff u v).mp he)
  have hh := out.expansion.bottleneck_cross
    (RuntimeTinyMiddleExpansion.root_owner_injective tiny middle out)
    (RuntimeTinyMiddleExpansion.attachment_leaf tiny middle out) hd hn
  have ht : out.middleLeaves.val=middle.result.terminalLeaf := funext out.middleLeaves.property
  exact hh.trans (congrArg (fun leaves =>forestBottleneckValue middle.result.forest middle.result.height leaves u v) ht)

end RuntimeTinyMiddleExpansion
end SSSP.Local
