import SSSP.Routing.StoredSampleContraction
import SSSP.Routing.StoredSampleWindows
import SSSP.Routing.StoredSampleQuotientWindow
import SSSP.Routing.StoredSampleSweepInit

/-! Runtime state carries retained sampled records. Pair-list projections below
occur only in specifications and proofs, never in the executed sweep. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

structure StoredSampleSweepState (G : PivotGraph) where
  uf : SmallLargeUF G.t
  remForest : List (SampledEdgeRecord G)
  remSorted : List (SampledEdgeRecord G)

def StoredSampleSweepState.pairView {G : PivotGraph} (state : StoredSampleSweepState G) :
    StoredSampleReference.SweepState G.t :=
  ⟨state.uf,state.remForest.map (fun r =>(r.source,r.target)),state.remSorted.map (fun r =>(r.source,r.target))⟩

structure StoredSampleSweepRes (G : PivotGraph) (S : SampleGraph G.t) (anchors : List ℝ) (k : ℕ) where
  cache : (b : Fin anchors.length)→Option (QuotientData S anchors[b.val])
  present : ∀(b : Fin anchors.length),b.val<k→(cache b).isSome=true
  state : StoredSampleSweepState G

def StoredSampleSweepRes.qds {G : PivotGraph} {S : SampleGraph G.t} {anchors : List ℝ} {k : ℕ}
    (out : StoredSampleSweepRes G S anchors k) (band : Fin anchors.length) (bound : band.val<k) :
    QuotientData S anchors[band.val] := (out.cache band).get (out.present band bound)

def StoredSampleSweepRes.pairView {G : PivotGraph} {S : SampleGraph G.t} {anchors : List ℝ} {k : ℕ}
    (out : StoredSampleSweepRes G S anchors k) : StoredSampleReference.SweepRes S anchors k :=
  ⟨out.qds,out.state.pairView⟩

structure StoredSampleSweepInv {G : PivotGraph} (S : SampleGraph G.t)
    (sorted forest : List (SampledEdgeRecord G)) (anchors : List ℝ) (k : ℕ) (hk : k≤anchors.length)
    (state : StoredSampleSweepState G) : Prop where
  reference : StoredSampleReference.SweepInv S (sorted.map fun r =>(r.source,r.target))
    (forest.map fun r =>(r.source,r.target)) anchors k hk state.pairView
  forest_weights : ∀r∈state.remForest,r.weight=S.w s(r.source,r.target)
  sorted_weights : ∀r∈state.remSorted,r.weight=S.w s(r.source,r.target)

 theorem dropStoredBelow_sublist (G : PivotGraph) (exponent : ℕ) (lower : ℝ)
    (records : List (SampledEdgeRecord G)) : (dropStoredBelow G exponent lower records).val.Sublist records := by
  induction records with
  | nil =>exact List.Sublist.refl []
  | cons record rest ih =>
    simp only [dropStoredBelow,Comp.bind_val',Comp.emit_val]
    split_ifs
    · exact ih.cons record
    · exact List.Sublist.refl _

 theorem takeStoredUpTo_sublist (G : PivotGraph) (upper : ℝ)
    (records : List (SampledEdgeRecord G)) : (takeStoredUpTo G upper records).val.Sublist records := by
  induction records with
  | nil =>exact List.Sublist.refl []
  | cons record rest ih =>
    simp only [takeStoredUpTo,Comp.bind_val',Comp.emit_val]
    split_ifs
    · exact ih.cons₂ record
    · exact List.nil_sublist _

end SSSP.Routing
