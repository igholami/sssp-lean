import SSSP.Local.SubthresholdBucketSparsity
import SSSP.Routing.SamplePrimitives
import SSSP.Primitives.DependentTableValues

/-! Comparison sorting is confined to the actual subthreshold components.
The running-time factor depends on the component size bound, not the ambient
block size. All grouping and sorting computations retain their real traces. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def sortSubthresholdEdgeBuckets {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) : Comp (Fin G.n→List (Fin G.m)) :=
  Comp.bind (buildSubthresholdEdgeBuckets out) fun buckets =>
    buildDependentTable (fun key=>SSSP.Routing.mergeSortComp G.w (buckets key))

 theorem sortSubthresholdEdgeBuckets_val {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) (key : Fin G.n) :
    (sortSubthresholdEdgeBuckets out).val key=
      (SSSP.Routing.mergeSortComp G.w ((buildSubthresholdEdgeBuckets out).val key)).val :=by
  simp only [sortSubthresholdEdgeBuckets,Comp.bind_val',buildDependentTable_val]

 theorem sortSubthresholdEdgeBuckets_perm {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) (key : Fin G.n) :
    ((sortSubthresholdEdgeBuckets out).val key).Perm ((buildSubthresholdEdgeBuckets out).val key) :=by
  rw [sortSubthresholdEdgeBuckets_val]
  exact SSSP.Routing.mergeSortComp_perm _ _

 theorem sortSubthresholdEdgeBuckets_sorted {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) (key : Fin G.n) :
    ((sortSubthresholdEdgeBuckets out).val key).Pairwise (fun a b=>G.w a≤G.w b) :=by
  rw [sortSubthresholdEdgeBuckets_val]
  exact SSSP.Routing.mergeSortComp_sorted _ _

 theorem buildSubthresholdEdgeBuckets_total_length {G : Multigraph}
    {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) :
    (∑key : Fin G.n,((buildSubthresholdEdgeBuckets out).val key).length)=out.retained.length :=by
  simp only [buildSubthresholdEdgeBuckets_val]
  simpa only [List.map_id] using bucket_sum_length
    (fun e : Fin G.m=>out.components.representative (G.u e)) id out.retained

 theorem sortSubthresholdEdgeBuckets_cost {G : Multigraph} (T : SpanningTree G)
    {selected : List (Fin G.m)} (hselected : selected.toFinset=T.edges) (hn : selected.Nodup)
    {cutoff : ℝ} (out : StoredSubthresholdComponents G selected cutoff) (sizeBound : ℕ)
    (hsmall : ∀key : Fin G.n,(Finset.univ.filter fun v=>out.components.representative v=key).card≤sizeBound) :
    (sortSubthresholdEdgeBuckets out).cost≤
      3*G.n+(9+3*Nat.clog 2 (sizeBound^2+2))*out.retained.length :=by
  let buckets:=buildSubthresholdEdgeBuckets out
  have hlen : ∀key : Fin G.n,(buckets.val key).length≤sizeBound^2 :=by
    intro key
    exact (subthreshold_bucket_length_le_square T hselected hn out key).trans
      (Nat.pow_le_pow_left (hsmall key) 2)
  have hsort : ∀key : Fin G.n,(SSSP.Routing.mergeSortComp G.w (buckets.val key)).cost≤
      3*Nat.clog 2 (sizeBound^2+2)*(buckets.val key).length :=by
    intro key
    have hs:=SSSP.Routing.mergeSortComp_cost_le G.w (buckets.val key)
    have hl:=Nat.clog_mono_right 2 (show (buckets.val key).length+2≤sizeBound^2+2 by have:=hlen key;omega)
    exact hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hl))
  have hsum : ((List.finRange G.n).map (fun key=>(SSSP.Routing.mergeSortComp G.w (buckets.val key)).cost)).sum≤
      3*Nat.clog 2 (sizeBound^2+2)*out.retained.length :=by
    have hg : ∀keys : List (Fin G.n),
        (keys.map (fun key=>(SSSP.Routing.mergeSortComp G.w (buckets.val key)).cost)).sum≤
          3*Nat.clog 2 (sizeBound^2+2)*(keys.map (fun key=>(buckets.val key).length)).sum :=by
      intro keys
      induction keys with
      | nil =>simp
      | cons key rest ih =>
        have hs:=hsort key
        simp only [List.map_cons,List.sum_cons]
        nlinarith
    have htotal : ((List.finRange G.n).map (fun key=>(buckets.val key).length)).sum=out.retained.length :=by
      rw [←List.ofFn_eq_map,List.sum_ofFn]
      exact buildSubthresholdEdgeBuckets_total_length out
    have hs:=hg (List.finRange G.n)
    rw [htotal] at hs
    exact hs
  have hb:=buildSubthresholdEdgeBuckets_cost out
  simp only [sortSubthresholdEdgeBuckets,Comp.bind_cost',buildDependentTable_cost]
  change buckets.cost+(2*G.n+((List.finRange G.n).map
    (fun key=>(SSSP.Routing.mergeSortComp G.w (buckets.val key)).cost)).sum)≤_
  change buckets.cost=G.n+9*out.retained.length at hb
  nlinarith


theorem componentSort_log_bound (b : ℕ) :
    Nat.clog 2 (b^2+2)≤2*Nat.clog 2 (b+2) :=by
  have hp:=Nat.le_pow_clog (by decide : 1<2) (b+2)
  have hs:=Nat.pow_le_pow_left hp 2
  have he : (2^Nat.clog 2 (b+2))^2=2^(2*Nat.clog 2 (b+2)) :=by rw [←pow_mul,Nat.mul_comm]
  rw [he] at hs
  exact Nat.clog_le_of_le_pow ((show b^2+2≤(b+2)^2 by nlinarith).trans hs)

end SSSP.Local
