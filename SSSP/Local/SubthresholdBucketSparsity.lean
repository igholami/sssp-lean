import SSSP.Local.StoredSubthresholdComponents
import SSSP.Primitives.BucketConstruction

/-! A selected-tree component with `s` vertices has at most `s²` retained edge
IDs. This deliberately simple bound suffices for an `O(log s)` comparison-sort
factor inside each tiny component, including multigraph inputs. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem spanningTree_endpoints_injective {G : Multigraph} (T : SpanningTree G)
    {e f : Fin G.m} (he : e∈T.edges) (hf : f∈T.edges)
    (hp : (G.u e,G.v e)=(G.u f,G.v f)) : e=f :=by
  by_contra hne
  have hmem : f∈T.edges.erase e :=Finset.mem_erase.mpr ⟨Ne.symm hne,hf⟩
  have hr : ReachableIn G (T.edges.erase e) (G.u e) (G.v e) :=
    reachableIn_of_edge hmem (Or.inl ⟨(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩)
  exact T.acyclic e he hr

noncomputable def readSubthresholdBucketKeys {G : Multigraph} (out : Fin G.n→Fin G.n) :
    List (Fin G.m) →Comp (List (Fin G.n×Fin G.m))
  | [] =>Comp.pure []
  | e::rest =>Comp.bind (Comp.emit .arrayRead (G.u e)) fun source =>
      Comp.bind (Comp.emit .arrayRead (out source)) fun key =>
      Comp.bind (Comp.emitN .arrayWrite 2 (key,e)) fun row =>
      Comp.bind (readSubthresholdBucketKeys out rest) fun tail =>
        Comp.emit .arrayWrite (row::tail)

theorem readSubthresholdBucketKeys_val {G : Multigraph} (out : Fin G.n→Fin G.n) (edges : List (Fin G.m)) :
    (readSubthresholdBucketKeys out edges).val=edges.map (fun e=>(out (G.u e),e)) :=by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>simp only [readSubthresholdBucketKeys,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,List.map_cons]

theorem readSubthresholdBucketKeys_cost {G : Multigraph} (out : Fin G.n→Fin G.n) (edges : List (Fin G.m)) :
    (readSubthresholdBucketKeys out edges).cost=5*edges.length :=by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    simp only [readSubthresholdBucketKeys,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,Comp.emit_val,
      Comp.emitN_val,ih,List.length_cons]
    omega

noncomputable def buildSubthresholdEdgeBuckets {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) : Comp (Fin G.n→List (Fin G.m)) :=
  Comp.bind (readSubthresholdBucketKeys out.components.representative out.retained) fun keys =>
    buildBuckets Prod.fst Prod.snd keys

 theorem buildSubthresholdEdgeBuckets_val {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) (key : Fin G.n) :
    (buildSubthresholdEdgeBuckets out).val key=
      out.retained.filter (fun e=>decide (out.components.representative (G.u e)=key)) :=by
  simp only [buildSubthresholdEdgeBuckets,Comp.bind_val',readSubthresholdBucketKeys_val,buildBuckets_val]
  rw [List.filter_map,List.map_map]
  change (out.retained.filter (fun e=>decide (out.components.representative (G.u e)=key))).map id=_
  exact List.map_id _

 theorem buildSubthresholdEdgeBuckets_cost {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) :
    (buildSubthresholdEdgeBuckets out).cost=G.n+9*out.retained.length :=by
  simp only [buildSubthresholdEdgeBuckets,Comp.bind_cost',buildBuckets_cost,
    readSubthresholdBucketKeys_cost,readSubthresholdBucketKeys_val,List.length_map]
  omega

 theorem subthreshold_bucket_length_le_square {G : Multigraph} (T : SpanningTree G)
    {selected : List (Fin G.m)} (hselected : selected.toFinset=T.edges) (hn : selected.Nodup)
    {cutoff : ℝ} (out : StoredSubthresholdComponents G selected cutoff) (key : Fin G.n) :
    ((buildSubthresholdEdgeBuckets out).val key).length≤
      (Finset.univ.filter fun v=>out.components.representative v=key).card^2 :=by
  let C : Finset (Fin G.n):=Finset.univ.filter fun v=>out.components.representative v=key
  let edges:=(buildSubthresholdEdgeBuckets out).val key
  have hedges : edges=out.retained.filter (fun e=>decide (out.components.representative (G.u e)=key)) :=
    buildSubthresholdEdgeBuckets_val out key
  have hrnd : out.retained.Nodup :=by rw [out.retained_eq];exact hn.filter _
  have hend : edges.Nodup :=by rw [hedges];exact hrnd.filter _
  have hselected_mem : ∀e∈out.retained,e∈T.edges :=by
    intro e he
    rw [←hselected]
    rw [out.retained_eq] at he
    exact List.mem_toFinset.mpr (List.mem_filter.mp he).1
  have hmap : ∀e∈edges.toFinset,(G.u e,G.v e)∈C×ˢC :=by
    intro e he
    have he' : e∈edges :=List.mem_toFinset.mp he
    rw [hedges] at he'
    obtain ⟨hem,hkey⟩:=List.mem_filter.mp he'
    have hsrc : out.components.representative (G.u e)=key :=of_decide_eq_true hkey
    have hsame : out.components.representative (G.u e)=out.components.representative (G.v e) :=
      (out.components.same_iff _ _).mpr (reachableIn_of_edge (List.mem_toFinset.mpr hem) (Or.inl ⟨rfl,rfl⟩))
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsrc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsame.symm.trans hsrc⟩⟩
  have hinj : Set.InjOn (fun e : Fin G.m=>(G.u e,G.v e)) (edges.toFinset : Set (Fin G.m)) :=by
    intro e he f hf hp
    have he' : e∈out.retained :=by rw [hedges] at he;exact (List.mem_filter.mp (List.mem_toFinset.mp he)).1
    have hf' : f∈out.retained :=by rw [hedges] at hf;exact (List.mem_filter.mp (List.mem_toFinset.mp hf)).1
    exact spanningTree_endpoints_injective T (hselected_mem e he') (hselected_mem f hf') hp
  have hc:=Finset.card_le_card_of_injOn (fun e : Fin G.m=>(G.u e,G.v e)) hmap hinj
  rw [List.toFinset_card_of_nodup hend,Finset.card_product] at hc
  change edges.length≤C.card^2
  nlinarith

end SSSP.Local
