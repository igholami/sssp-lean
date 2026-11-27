import SSSP.Local.RuntimeTinyMiddleExpansion
import SSSP.Local.RuntimeMiddleConnectivity

/-! The actual combined tiny/middle forest has precisely the computed global
terminal components. Its physical leaves can therefore replace those global
terminals in one further implemented expansion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

 theorem root_iff (presence : RuntimeMiddleGridPresence prelude)
    (u v : Fin computed.prepared.packing.arrays.inverse.size) :
    out.expansion.result.forest.rootOf (out.expansion.result.terminalLeaf u)=
      out.expansion.result.forest.rootOf (out.expansion.result.terminalLeaf v) ↔
        runtimeGlobalTerminalSpec p prelude representative u=runtimeGlobalTerminalSpec p prelude representative v := by
  have hroot : ∀s,out.expansion.forest.rootOf (out.expansion.leaf s)=
      Fin.castAdd tiny.result.size (middle.result.forest.rootOf (middle.result.terminalLeaf s)) := by
    intro s
    rw [out.expansion.forest_eq,out.expansion.leaf_eq]
    rw [ForestLeafExpansion.rootOf_image]
    have howner := out.expansion.labels.descendant (out.tinyLeaves.val s) s (tiny.result.forest.isAncestor_refl _)
    rw [howner,out.middleLeaves.property s]
  have hcarrier : out.expansion.forest.sameComponent (out.expansion.leaf u) (out.expansion.leaf v) ↔
      middle.result.forest.sameComponent (middle.result.terminalLeaf u) (middle.result.terminalLeaf v) := by
    change out.expansion.forest.rootOf (out.expansion.leaf u)=out.expansion.forest.rootOf (out.expansion.leaf v) ↔_
    rw [hroot u,hroot v]
    constructor
    · intro he
      apply Fin.ext
      exact congrArg (fun w : Fin (middle.result.size+tiny.result.size) =>w.val) he
    · intro he
      exact congrArg (Fin.castAdd tiny.result.size) he
  have hs := TerminalForestExpansion.sameComponent middle.result.forest tiny.result.forest
    middle.result.height tiny.result.height out.tinyLeaves.val out.middleLeaves.val out.expansion u v
  exact hs.trans (hcarrier.trans (middle.root_iff presence u v))

end RuntimeTinyMiddleExpansion
end SSSP.Local
