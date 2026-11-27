import SSSP.Routing.StoredSampleQuotientStep

/-! Monotone band contraction using actual retained sampled records, one
initialized UF and a materialized dependent result cache. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def buildStoredQuotientsSweep (G : PivotGraph) (ht : 2≤G.t) (S : SampleGraph G.t)
    (sorted : List (SampledEdgeRecord G))
    (sorted_weights : ∀r∈sorted,r.weight=S.w s(r.source,r.target))
    (perm : (sorted.map fun r =>(r.source,r.target)).Perm S.edgeList)
    (sorted_order : (sorted.map fun r =>(r.source,r.target)).Pairwise (fun p q =>S.w s(p.1,p.2)≤S.w s(q.1,q.2)))
    (anchors : List ℝ) (positive : ∀a∈anchors,0<a)
    (spacing : ∀i (hi : i+1<anchors.length),(TParam G.t : ℝ)*anchors[i]≤anchors[i+1])
    (forest : List (SampledEdgeRecord G))
    (forest_weights : ∀r∈forest,r.weight=S.w s(r.source,r.target))
    (forest_order : (forest.map fun r =>(r.source,r.target)).Pairwise (fun p q =>S.w s(p.1,p.2)≤S.w s(q.1,q.2)))
    (light : ∀(W : ℝ)(x y : Fin G.t),SubReachable (S.E.filter fun e =>S.w e<W) x y ↔
      SubReachable (((forest.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).toFinset.filter fun e =>S.w e<W) x y) :
    ∀(k : ℕ)(hk : k≤anchors.length),
      Comp {out : StoredSampleSweepRes G S anchors k //StoredSampleSweepInv S sorted forest anchors k hk out.state}
  | 0,hk =>
    Comp.bind (buildStoredSampleSweepInit G.t) fun initial =>
    Comp.bind (buildStoredSampleEmptyCache (fun band : Fin anchors.length =>QuotientData S anchors[band.val])) fun cache =>by
      let out : StoredSampleSweepRes G S anchors 0 :=
        ⟨cache,(by intro band impossible;omega),⟨initial.val,forest,sorted⟩⟩
      have invariant : StoredSampleSweepInv S sorted forest anchors 0 hk out.state := by
        constructor
        · change StoredSampleReference.SweepInv S (sorted.map fun r =>(r.source,r.target))
            (forest.map fun r =>(r.source,r.target)) anchors 0 hk
            ⟨initial.val,forest.map (fun r =>(r.source,r.target)),sorted.map (fun r =>(r.source,r.target))⟩
          rw [initial.property]
          exact (StoredSampleReference.buildQuotientsSweep ht S (sorted.map fun r =>(r.source,r.target)) perm sorted_order
            anchors positive spacing (forest.map fun r =>(r.source,r.target)) forest_order light 0 hk).val.property
        · exact forest_weights
        · exact sorted_weights
      exact Comp.pure ⟨out,invariant⟩
  | k+1,hk =>
    Comp.bind (buildStoredQuotientsSweep G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light k (by omega)) fun prev =>
      buildStoredQuotientsStep G ht S sorted perm anchors positive spacing forest light k hk prev.val prev.property

noncomputable def buildAllStoredQuotients (G : PivotGraph) (ht : 2≤G.t) (S : SampleGraph G.t)
    (sorted : List (SampledEdgeRecord G))
    (sorted_weights : ∀r∈sorted,r.weight=S.w s(r.source,r.target))
    (perm : (sorted.map fun r =>(r.source,r.target)).Perm S.edgeList)
    (sorted_order : (sorted.map fun r =>(r.source,r.target)).Pairwise (fun p q =>S.w s(p.1,p.2)≤S.w s(q.1,q.2)))
    (anchors : List ℝ) (positive : ∀a∈anchors,0<a)
    (spacing : ∀i (hi : i+1<anchors.length),(TParam G.t : ℝ)*anchors[i]≤anchors[i+1])
    (forest : List (SampledEdgeRecord G))
    (forest_weights : ∀r∈forest,r.weight=S.w s(r.source,r.target))
    (forest_order : (forest.map fun r =>(r.source,r.target)).Pairwise (fun p q =>S.w s(p.1,p.2)≤S.w s(q.1,q.2)))
    (light : ∀(W : ℝ)(x y : Fin G.t),SubReachable (S.E.filter fun e =>S.w e<W) x y ↔
      SubReachable (((forest.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).toFinset.filter fun e =>S.w e<W) x y) :
    Comp (∀band : Fin anchors.length,QuotientData S anchors[band.val]) :=
  Comp.bind (buildStoredQuotientsSweep G ht S sorted sorted_weights perm sorted_order anchors positive spacing
    forest forest_weights forest_order light anchors.length (le_refl _)) fun out =>
      Comp.pure (fun band =>out.val.qds band band.isLt)

end SSSP.Routing
