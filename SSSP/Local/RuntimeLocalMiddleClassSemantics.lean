import SSSP.Local.RuntimeMiddleEventThresholds
import SSSP.Local.RuntimeLocalQueryLocalization
import SSSP.Local.RuntimeTinyMiddleBottleneck
import SSSP.Local.RuntimeTinyHeightBounds
import SSSP.Local.RuntimeLocalGlobalLeaves

/-! The completed graft retains the exact middle-class threshold semantics.
Global parent gaps exclude remote fibers; tiny subtrees lie strictly below
the event's class. -/
set_option autoImplicit false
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

theorem middle_event_thresholds (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
 (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
 (originals : global.events.map ClassifiedJoinRecord.original=
  runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
 (event : RuntimeMiddleJoinEvent p prelude)
 (u v : Fin computed.prepared.packing.arrays.inverse.size)
 (hu : computed.prepared.partition.stateBlock u=event.original.1) :
 (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v<
   (event.lower : WithTop ℝ) ↔DirThresholdSCC G T data.decomp (fun w =>w<event.lower)
    (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v)) ∧
 (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf u v≤
   (event.lower : WithTop ℝ) ↔DirThresholdSCC G T data.decomp (fun w =>w<2*event.lower)
    (computed.prepared.packing.index.symm u) (computed.prepared.packing.index.symm v)) := by
 let q := forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf
 let qm := forestBottleneckValue inner.middle.result.forest inner.middle.result.height inner.middle.result.terminalLeaf
 have ht := inner.middle.event_thresholds inner.tiny.source hmst inner.presence lower event u v hu
 have hcut : (prelude.cutoffs.2 (computed.prepared.partition.stateBlock u)).value≤event.lower :=
   (congrArg (fun B =>(prelude.cutoffs.2 B).value) hu).le.trans (event.cutoff_le_lower lower)
 have hsame : q u v≤(event.lower : WithTop ℝ) →inner.global.val u=inner.global.val v := by
   apply out.weak_query_same_unaligned_global hmst cuts hcuts originals u v event.lower
   · exact (congrArg (fun B =>(prelude.cutoffs.2 B).classID) hu).trans event.unaligned
   · intro record name key hname
     have hn : p.blockNames event.original.1=some (record,name,key) := (congrArg p.blockNames hu).symm.trans hname
     exact event.lower_lt_halfName hmst hlarge record name key hn
 have hmid_same : qm u v≤(event.lower : WithTop ℝ) →inner.global.val u=inner.global.val v := by
   intro hq
   have hc := sameComponent_of_bottleneck_le inner.middle.result.forest inner.middle.result.height
     inner.middle.result.terminalLeaf u v event.lower hq
   have he := (inner.middle.root_iff inner.presence u v).mp hc
   exact (inner.global.property u).trans (he.trans (inner.global.property v).symm)
 have hequiv : (q u v<(event.lower : WithTop ℝ) ↔qm u v<(event.lower : WithTop ℝ)) ∧
     (q u v≤(event.lower : WithTop ℝ) ↔qm u v≤(event.lower : WithTop ℝ)) := by
   by_cases hg : inner.global.val u=inner.global.val v
   · by_cases hr : inner.representative.val u=inner.representative.val v
     · have hscc := inner.tiny.source.sameRepresentative_strict_scc inner.representative hmst hlarge
         event.lower event.lower_pos u v hcut hr
       have hm : qm u v<(event.lower : WithTop ℝ) := ht.1.mpr hscc
       have htiny := inner.tiny.sameRepresentative_bottleneck_lt inner.representative event.lower event.lower_pos u v hcut hr
       have hq : q u v<(event.lower : WithTop ℝ) :=
         ((out.bottleneck_inner u v hg).trans (inner.joined.bottleneck_tiny u v hr)).trans_lt htiny
       exact ⟨⟨fun _ =>hm,fun _ =>hq⟩,⟨fun _ =>hm.le,fun _ =>hq.le⟩⟩
     · have he : q u v=qm u v := (out.bottleneck_inner u v hg).trans (inner.joined.bottleneck_middle u v hr)
       exact ⟨Iff.of_eq (congrArg (fun x : WithTop ℝ =>x<(event.lower : WithTop ℝ)) he),
         Iff.of_eq (congrArg (fun x : WithTop ℝ =>x≤(event.lower : WithTop ℝ)) he)⟩
   · exact ⟨⟨fun h =>False.elim (hg (hsame h.le)),
         fun h =>False.elim (hg (hmid_same h.le))⟩,
       ⟨fun h =>False.elim (hg (hsame h)),fun h =>False.elim (hg (hmid_same h))⟩⟩
 exact ⟨hequiv.1.trans ht.1,hequiv.2.trans ht.2⟩
theorem positive_middle_query_event
 (a b : Fin computed.prepared.packing.arrays.inverse.size) (H : ℝ) (hH : 0<H)
 (hg : inner.global.val a=inner.global.val b)
 (hr : inner.representative.val a≠inner.representative.val b)
 (hq : forestBottleneckValue out.expansion.result.forest out.expansion.result.height
  out.expansion.result.terminalLeaf a b=(H : WithTop ℝ)) :
 ∃event∈inner.middle.ordered,event.lower=H ∧event.original.1=computed.prepared.partition.stateBlock a := by
 have hm : forestBottleneckValue inner.middle.result.forest inner.middle.result.height
   inner.middle.result.terminalLeaf a b=(H : WithTop ℝ) :=
   ((out.bottleneck_inner a b hg).trans (inner.joined.bottleneck_middle a b hr)).symm.trans hq
 exact inner.middle.positive_query_event a b H hH hm

theorem middle_event_pair_boundaries (hmst : T.IsMST) (lower : RuntimeSeparateLowerBound prelude)
 (cuts : List (Fin (reducedGraph G T).m)) (hcuts : ∀e∈cuts,e∈data.decomp.cutEdges)
 (originals : global.events.map ClassifiedJoinRecord.original=
  runtimeGlobalJoinOriginals p prelude packing cuts (runtimeGlobalTerminalSpec p prelude inner.representative))
 (event : RuntimeMiddleJoinEvent p prelude)
 (a : Fin computed.prepared.packing.arrays.inverse.size)
 (ha : computed.prepared.partition.stateBlock a=event.original.1) :
 (∀s t,forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
   (event.lower : WithTop ℝ) →
   (forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t<
    (event.lower : WithTop ℝ) ↔DirThresholdSCC G T data.decomp (fun w =>w<event.lower)
     (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t))) ∧
 (∀s,forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
   (event.lower : WithTop ℝ) →∀t,
   (DirThresholdSCC G T data.decomp (fun w =>w<2*event.lower)
     (computed.prepared.packing.index.symm s) (computed.prepared.packing.index.symm t) ↔
    forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf s t≤
     (event.lower : WithTop ℝ))) := by
 have hblock : ∀s,forestBottleneckValue out.expansion.result.forest out.expansion.result.height out.expansion.result.terminalLeaf a s≤
   (event.lower : WithTop ℝ) →computed.prepared.partition.stateBlock s=event.original.1 := by
   intro s hs
   have hg := out.weak_query_same_unaligned_global hmst cuts hcuts originals a s event.lower
     ((congrArg (fun B =>(prelude.cutoffs.2 B).classID) ha).trans event.unaligned)
     (fun record name key hn =>event.lower_lt_halfName hmst hlarge record name key
       ((congrArg p.blockNames ha).symm.trans hn)) hs
   have he := (inner.global.property a).symm.trans (hg.trans (inner.global.property s))
   have ha' := runtimeGlobalTerminalSpec_block p prelude inner.representative a
   have hs' := runtimeGlobalTerminalSpec_block p prelude inner.representative s
   exact hs'.symm.trans (((congrArg computed.prepared.partition.stateBlock he).symm.trans ha').trans ha)
 constructor
 · intro s t hs
   exact (out.middle_event_thresholds hmst lower cuts hcuts originals event s t (hblock s hs)).1
 · intro s hs t
   exact (out.middle_event_thresholds hmst lower cuts hcuts originals event s t (hblock s hs)).2.symm

end RuntimeLocalGlobalExpansion
end SSSP.Local
