import SSSP.Local.RuntimeGlobalStrictClassSemantics
import SSSP.Local.RuntimeLocalMiddleClassSemantics
import SSSP.Local.RuntimeTinyPairSemantics
import SSSP.Local.RuntimeGlobalConnectivitySemantics
import SSSP.Local.RealThresholdPairSemantics

/-! The three actual retained query branches establish all local forest pair
boundaries. Only structural facts from the executed preparation are inputs. -/
set_option autoImplicit false
-- Avoid repeated deep expression scans in the optional unused-section-variable linter.
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
 {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
 {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
 {p : RuntimeNamedSupportPrelude G T data computed} {prelude : StoredLocalTypeIData p}
 {hlarge : 2*(L G.n)^4<G.n} {inner : RuntimeLocalInnerData p prelude hlarge}
 {packing : PackedVertexData data.pivotVertices} {global : RuntimeGlobalJoinForest p packing}
namespace RuntimeLocalGlobalExpansion
variable (out : RuntimeLocalGlobalExpansion inner packing global)
 (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
 (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e,e∈cuts ↔e∈data.decomp.cutEdges)
 (originals : global.events.map ClassifiedJoinRecord.original=
  runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))

include hmst lower cuts hcuts originals

theorem real_pair_boundaries (a b : Fin computed.prepared.packing.arrays.inverse.size)
 (H : ℝ) (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
  out.expansion.result.terminalLeaf a b=(H : WithTop ℝ)) (hH : 0<H) :
 RealPairBoundaries out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
  (fun P s t =>DirThresholdSCC G T data.decomp P
   (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t)) a H := by
 let F := out.expansion.result.forest
 let height := out.expansion.result.height
 let leaf := out.expansion.result.terminalLeaf
 let S := fun P s t =>DirThresholdSCC G T data.decomp P
   (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t)
 change RealPairBoundaries F height leaf S a H
 by_cases hg : inner.global.val a=inner.global.val b
 · by_cases hr : inner.representative.val a=inner.representative.val b
   · have hb := out.tiny_pair_boundaries hmst lower cuts (fun e he =>(hcuts e).mp he) originals a b H hH hr hq
     exact ⟨fun s t hs _ =>hb.1 s t hs,
       ⟨fun w =>w≤H,hH.le,fun hxy hy =>hxy.trans hy,fun w hw =>by linarith only [hw,hH],hb.2⟩⟩
   · have hex := out.positive_middle_query_event a b H hH hg hr hq
     let event := Classical.choose hex
     have hmeta := Classical.choose_spec hex
     have he : event.lower=H := hmeta.2.1
     have hB : computed.prepared.partition.stateBlock a=event.original.1 := hmeta.2.2.symm
     have hb := out.middle_event_pair_boundaries hmst lower cuts (fun e he =>(hcuts e).mp he) originals event a hB
     have hp : RealPairBoundaries F height leaf S a event.lower :=
       ⟨fun s t hs _ =>hb.1 s t hs,
         ⟨fun w =>w<2*event.lower,by have hh:=event.lower_pos;linarith only [hh],
           fun hxy hy =>hxy.trans_lt hy,fun _ hw =>hw.le,hb.2⟩⟩
     exact Eq.mp (congrArg (RealPairBoundaries F height leaf S a) he) hp
 · have hb := out.global_pair_boundaries hmst lower cuts hcuts originals a b H hH hg hq
   exact ⟨hb.1,⟨fun w =>w<2*H,by linarith only [hH],fun hxy hy =>hxy.trans_lt hy,fun _ hw =>hw.le,hb.2⟩⟩

theorem realThresholdPairSemantics :
 RealThresholdPairSemantics out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
  (fun P s t =>DirThresholdSCC G T data.decomp P
   (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t)) where
 global_scc := out.global_scc hmst cuts hcuts originals
 strict_boundary := fun a b H hq hH =>(out.real_pair_boundaries hmst lower cuts hcuts originals a b H hq hH).1
 upper_boundary := fun a b H hq hH =>(out.real_pair_boundaries hmst lower cuts hcuts originals a b H hq hH).2
end RuntimeLocalGlobalExpansion
end SSSP.Local
