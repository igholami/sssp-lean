import SSSP.Local.RuntimeThetaJoinClasses
import SSSP.Local.NamedSupportLookup

/-! Classify retained corridor edges using their actual owner-tree LCA names.
The corridor-cut certificate identifies the stored LCA height with the edge
weight; no global real search or comparison sort is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

 theorem local_cut_sigma_eq (e : Fin (reducedGraph G T).m) (he : e∈data.decomp.cutEdges) :
    data.decomp.sigma (data.decomp.owner ((reducedGraph G T).u e))
      (data.decomp.owner ((reducedGraph G T).v e))=(reducedGraph G T).w e := by
  obtain ⟨p,hp,q,hq,hne,hpath,hw,ho⟩:=data.decomp.corridor_cut_spec e he
  rcases ho with ⟨hu,hv⟩|⟨hv,hu⟩
  · rw [hu,hv]
    exact hw.symm
  · rw [hu,hv,data.decomp.sigma_comm]
    exact hw.symm

noncomputable def classifyRuntimeCorridorJoin (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (e : Fin (reducedGraph G T).m) (he : e∈data.decomp.cutEdges) :
    Comp {out : ClassifiedJoinRecord p.grid.grid k //out.original=corridorJoinRecord G T data.decomp index e} := by
  let query:=queryMacroBottleneckName p.index e
  let branch:=Comp.emit .branch query.val
  have hp : query.val.isSome=true :=by
    have hs:=local_cut_sigma_eq e he
    have hh:=queryOwnerBottleneckName_present p.index ((reducedGraph G T).u e) ((reducedGraph G T).v e)
      (by rw [hs];exact (reducedGraph G T).w_pos e)
    simpa only [query,queryMacroBottleneckName,Comp.bind_val',Comp.emit_val] using hh
  let run : Comp {out : ClassifiedJoinRecord p.grid.grid k //out.original=corridorJoinRecord G T data.decomp index e} :=
    match hq : branch.val with
    | none =>by
      have hq' : query.val=none :=hq
      rw [hq'] at hp
      cases hp
    | some (name,key) =>by
      have hq' : (queryOwnerBottleneckName p.index ((reducedGraph G T).u e) ((reducedGraph G T).v e)).val=some (name,key) :=hq
      have hn:=queryOwnerBottleneckName_found p.index _ _ name key hq'
      have hk : key=(reducedGraph G T).w e :=hn.2.trans (local_cut_sigma_eq e he)
      have hpos : 0<key :=by rw [hk];exact (reducedGraph G T).w_pos e
      have hv : name∈p.supports.map NamedSupportRow.name :=p.positive_name name (by rw [hn.1];exact hpos)
      have hw : p.catalogue.supports[(p.catalogue.nameIndex name hv).val].1≤(reducedGraph G T).w e ∧
          (reducedGraph G T).w e≤p.catalogue.supports[(p.catalogue.nameIndex name hv).val].2 :=by
        obtain ⟨row,hr,hrow,hs⟩:=p.catalogue.support_at_name name hv
        have hN : (1 : ℝ)≤G.n :=by exact_mod_cast G.n_pos
        have hp16 : (1 : ℝ)≤(G.n : ℝ)^16 :=one_le_pow₀ hN
        constructor
        · rw [hs]
          exact row.lower_le_key.trans_eq (by rw [hrow,hn.1,hk])
        · rw [hs,row.upper_eq,hrow,hn.1,←hk]
          nlinarith
      let u:=Comp.emit .arrayRead ((reducedGraph G T).u e)
      let v:=Comp.emit .arrayRead ((reducedGraph G T).v e)
      let source:=Comp.emit .arrayRead (index (.inr ⟨data.decomp.owner u.val,data.decomp.owner_mem_A _⟩))
      let target:=Comp.emit .arrayRead (index (.inr ⟨data.decomp.owner v.val,data.decomp.owner_mem_A _⟩))
      let weight:=Comp.emit .arrayRead ((reducedGraph G T).w e)
      let classified:=classifyCachedNamedWeight p.catalogue p.grid.grid (26*L G.n)
        (fun id =>(p.grid.frames id).window) name hv weight.val hw
      let lower:=Comp.emit .arrayRead (p.grid.grid.base classified.val.val)
      let stored:=Comp.emitN .arrayWrite 5 (source.val,target.val,weight.val,classified.val.val,lower.val)
      exact {
        val:=⟨{
          original:=(stored.val.1,stored.val.2.1,stored.val.2.2.1)
          classID:=stored.val.2.2.2.1
          lower:=stored.val.2.2.2.2
          lower_eq:=rfl
          lower_le:=classified.val.property.1
          upper_lt:=classified.val.property.2 },rfl⟩
        trace:=u.trace++v.trace++source.trace++target.trace++weight.trace++classified.trace++lower.trace++stored.trace }
  exact {val:=run.val,trace:=query.trace++branch.trace++run.trace}


theorem classifyRuntimeCorridorJoin_cost (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (e : Fin (reducedGraph G T).m) (he : e∈data.decomp.cutEdges) :
    (classifyRuntimeCorridorJoin p index e he).cost≤
      20*treeQueryOverhead+56+32*(Nat.clog 2 (26*L G.n+2)+1) := by
  have hqCost:=queryMacroBottleneckName_cost p.index e
  unfold classifyRuntimeCorridorJoin
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · rename_i hq
    have hs:=local_cut_sigma_eq e he
    have hp:=queryOwnerBottleneckName_present p.index ((reducedGraph G T).u e) ((reducedGraph G T).v e)
      (by rw [hs];exact (reducedGraph G T).w_pos e)
    have hp' : (queryMacroBottleneckName p.index e).val.isSome=true :=by
      simpa only [queryMacroBottleneckName,Comp.bind_val',Comp.emit_val] using hp
    rw [hq] at hp'
    cases hp'
  · rename_i name key hq
    have hq' : (queryOwnerBottleneckName p.index ((reducedGraph G T).u e) ((reducedGraph G T).v e)).val=some (name,key) :=hq
    have hn:=queryOwnerBottleneckName_found p.index _ _ name key hq'
    have hk : key=(reducedGraph G T).w e :=hn.2.trans (local_cut_sigma_eq e he)
    have hpos : 0<key :=by rw [hk];exact (reducedGraph G T).w_pos e
    have hv : name∈p.supports.map NamedSupportRow.name :=p.positive_name name (by rw [hn.1];exact hpos)
    have hw : p.catalogue.supports[(p.catalogue.nameIndex name hv).val].1≤(reducedGraph G T).w e ∧
        (reducedGraph G T).w e≤p.catalogue.supports[(p.catalogue.nameIndex name hv).val].2 :=by
      obtain ⟨row,hr,hrow,hs⟩:=p.catalogue.support_at_name name hv
      have hN : (1 : ℝ)≤G.n :=by exact_mod_cast G.n_pos
      have hp16 : (1 : ℝ)≤(G.n : ℝ)^16 :=one_le_pow₀ hN
      constructor
      · rw [hs]
        exact row.lower_le_key.trans_eq (by rw [hrow,hn.1,hk])
      · rw [hs,row.upper_eq,hrow,hn.1,←hk]
        nlinarith
    have hc:=classifyCachedNamedWeight_cost p.catalogue p.grid.grid (26*L G.n)
      (fun id =>(p.grid.frames id).window) name hv ((reducedGraph G T).w e) hw
    change (classifyCachedNamedWeight p.catalogue p.grid.grid (26*L G.n)
      (fun id =>(p.grid.frames id).window) name hv ((reducedGraph G T).w e) hw).trace.length≤_ at hc
    change (queryMacroBottleneckName p.index e).trace.length≤_ at hqCost
    simp only [List.length_append,Comp.emitN,List.length_replicate,List.length_cons,List.length_nil]
    omega

noncomputable def buildRuntimeCorridorJoinClasses (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k) :
    (cuts : List (Fin (reducedGraph G T).m)) →(∀e∈cuts,e∈data.decomp.cutEdges) →
      Comp (List (ClassifiedJoinRecord p.grid.grid k))
  | [],_ =>Comp.pure []
  | e::rest,hcuts =>Comp.bind (classifyRuntimeCorridorJoin p index e (hcuts e List.mem_cons_self)) fun head =>
      Comp.bind (buildRuntimeCorridorJoinClasses p index rest
        (fun f hf =>hcuts f (List.mem_cons_of_mem _ hf))) fun tail =>
          Comp.emit .arrayWrite (head.val::tail)

theorem buildRuntimeCorridorJoinClasses_originals (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e∈cuts,e∈data.decomp.cutEdges) :
    (buildRuntimeCorridorJoinClasses p index cuts hc).val.map ClassifiedJoinRecord.original=
      cuts.map (corridorJoinRecord G T data.decomp index) := by
  induction cuts with
  | nil =>rfl
  | cons e rest ih =>
    simp only [buildRuntimeCorridorJoinClasses,Comp.bind_val',Comp.emit_val,List.map_cons,
      (classifyRuntimeCorridorJoin p index e (hc e List.mem_cons_self)).val.property]
    rw [ih]

theorem buildRuntimeCorridorJoinClasses_cost (p : RuntimeNamedSupportPrelude G T data computed)
    {k : ℕ} (index : JoinVertex G T data.decomp ≃ Fin k)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e∈cuts,e∈data.decomp.cutEdges) :
    (buildRuntimeCorridorJoinClasses p index cuts hc).cost≤
      (20*treeQueryOverhead+57+32*(Nat.clog 2 (26*L G.n+2)+1))*cuts.length := by
  induction cuts with
  | nil =>rfl
  | cons e rest ih =>
    have hh:=classifyRuntimeCorridorJoin_cost p index e (hc e List.mem_cons_self)
    have ht:=ih (fun f hf =>hc f (List.mem_cons_of_mem _ hf))
    simp only [buildRuntimeCorridorJoinClasses,Comp.bind_cost',Comp.emit_cost,List.length_cons]
    nlinarith

end SSSP.Local
