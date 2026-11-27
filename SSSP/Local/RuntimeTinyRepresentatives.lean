import SSSP.Local.StoredLocalTypeIOrders

/-! Materialize tiny-component representatives in the shared packed-state
address space. Each actual block vertex is scanned once; there is no search
for a semantic inverse of a block embedding. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    {p : RuntimeNamedSupportPrelude G T data computed}
    (prelude : StoredLocalTypeIData p)

noncomputable def scatterRuntimeTinyBlock (B : Fin computed.prepared.partition.size) :
    List (Fin (computed.trees B).block.graph.n) →
      (Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size) →
      Comp (Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size)
  | [],out => Comp.pure out
  | i::rest,out =>
      Comp.bind (Comp.emit .arrayRead ((computed.trees B).block.embed i)) fun source =>
      Comp.bind (Comp.emit .arrayRead ((prelude.components B).components.representative i)) fun localRep =>
      Comp.bind (Comp.emit .arrayRead ((computed.trees B).block.embed localRep)) fun representative =>
      Comp.bind (Comp.emit .arrayWrite (Function.update out source representative)) fun next =>
        scatterRuntimeTinyBlock B rest next

 theorem scatterRuntimeTinyBlock_at (B : Fin computed.prepared.partition.size)
    (nodes : List (Fin (computed.trees B).block.graph.n))
    (out : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size)
    (i : Fin (computed.trees B).block.graph.n) (hi : i∈nodes) :
    (scatterRuntimeTinyBlock prelude B nodes out).val ((computed.trees B).block.embed i)=
      (computed.trees B).block.embed ((prelude.components B).components.representative i) := by
  induction nodes generalizing out with
  | nil => simp at hi
  | cons j rest ih =>
    simp only [scatterRuntimeTinyBlock,Comp.bind_val',Comp.emit_val]
    by_cases hm : i∈rest
    · exact ih _ hm
    · have he : i=j := (List.mem_cons.mp hi).resolve_right hm
      subst j
      have hnone : ∀v∈rest,(computed.trees B).block.embed v≠(computed.trees B).block.embed i := by
        intro v hv he
        exact hm ((computed.trees B).block.injective he ▸ hv)
      have untouched : ∀(nodes : List (Fin (computed.trees B).block.graph.n))
          (initial : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size),
          (∀v∈nodes,(computed.trees B).block.embed v≠(computed.trees B).block.embed i) →
          (scatterRuntimeTinyBlock prelude B nodes initial).val ((computed.trees B).block.embed i)=
            initial ((computed.trees B).block.embed i) := by
        intro nodes
        induction nodes with
        | nil => intro initial _;rfl
        | cons v vs ihv =>
          intro initial hh
          simp only [scatterRuntimeTinyBlock,Comp.bind_val',Comp.emit_val]
          rw [ihv _ (fun z hz =>hh z (List.mem_cons_of_mem _ hz)),
            Function.update_of_ne (Ne.symm (hh v List.mem_cons_self))]
      rw [untouched _ _ hnone,Function.update_self]

 theorem scatterRuntimeTinyBlock_untouched (B : Fin computed.prepared.partition.size)
    (nodes : List (Fin (computed.trees B).block.graph.n))
    (out : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size)
    (v : Fin computed.prepared.packing.arrays.inverse.size)
    (h : ∀i∈nodes,(computed.trees B).block.embed i≠v) :
    (scatterRuntimeTinyBlock prelude B nodes out).val v=out v := by
  induction nodes generalizing out with
  | nil => rfl
  | cons i rest ih =>
    simp only [scatterRuntimeTinyBlock,Comp.bind_val',Comp.emit_val]
    rw [ih _ (fun j hj =>h j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (Ne.symm (h i List.mem_cons_self))]

@[simp] theorem scatterRuntimeTinyBlock_cost (B : Fin computed.prepared.partition.size)
    (nodes : List (Fin (computed.trees B).block.graph.n))
    (out : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size) :
    (scatterRuntimeTinyBlock prelude B nodes out).cost=4*nodes.length := by
  induction nodes generalizing out with
  | nil => rfl
  | cons i rest ih =>
    simp only [scatterRuntimeTinyBlock,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

noncomputable def scatterRuntimeTinyBlocks : List (Fin computed.prepared.partition.size) →
    (Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size) →
      Comp (Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size)
  | [],out => Comp.pure out
  | B::rest,out => Comp.bind (scatterRuntimeTinyBlocks rest out) fun tail =>
      Comp.bind (Comp.emit .arrayRead B) fun blockId =>
        scatterRuntimeTinyBlock prelude blockId (List.finRange _) tail

 theorem runtimeBlockEmbeds_disjoint
    (B C : Fin computed.prepared.partition.size) (h : B≠C)
    (i : Fin (computed.trees B).block.graph.n) (j : Fin (computed.trees C).block.graph.n) :
    (computed.trees B).block.embed i≠(computed.trees C).block.embed j := by
  intro he
  have hB : computed.prepared.partition.stateBlock ((computed.trees B).block.embed i)=B :=
    ((computed.trees B).block.range_iff _).mpr ⟨i,rfl⟩
  have hC : computed.prepared.partition.stateBlock ((computed.trees C).block.embed j)=C :=
    ((computed.trees C).block.range_iff _).mpr ⟨j,rfl⟩
  exact h (hB.symm.trans ((congrArg computed.prepared.partition.stateBlock he).trans hC))

 theorem scatterRuntimeTinyBlocks_at (blocks : List (Fin computed.prepared.partition.size))
    (out : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size)
    (B : Fin computed.prepared.partition.size) (hB : B∈blocks)
    (i : Fin (computed.trees B).block.graph.n) :
    (scatterRuntimeTinyBlocks prelude blocks out).val ((computed.trees B).block.embed i)=
      (computed.trees B).block.embed ((prelude.components B).components.representative i) := by
  induction blocks with
  | nil => simp at hB
  | cons C rest ih =>
    simp only [scatterRuntimeTinyBlocks,Comp.bind_val',Comp.emit_val]
    by_cases he : B=C
    · subst C
      exact scatterRuntimeTinyBlock_at prelude B _ _ i (List.mem_finRange _)
    · rw [scatterRuntimeTinyBlock_untouched prelude C _ _ _
        (fun j _ =>runtimeBlockEmbeds_disjoint C B (Ne.symm he) j i)]
      exact ih (List.mem_of_ne_of_mem he hB)

 theorem scatterRuntimeTinyBlocks_cost (blocks : List (Fin computed.prepared.partition.size))
    (out : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size) :
    (scatterRuntimeTinyBlocks prelude blocks out).cost=
      blocks.length+4*(blocks.map (fun B =>(computed.trees B).block.graph.n)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [scatterRuntimeTinyBlocks,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      scatterRuntimeTinyBlock_cost,List.length_finRange,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

noncomputable def buildRuntimeTinyRepresentatives : Comp
    {representative : Fin computed.prepared.packing.arrays.inverse.size→Fin computed.prepared.packing.arrays.inverse.size //
      ∀B i,representative ((computed.trees B).block.embed i)=
        (computed.trees B).block.embed ((prelude.components B).components.representative i)} :=
  let initial := Comp.emitN .arrayWrite computed.prepared.packing.arrays.inverse.size (fun v=>v)
  let run := scatterRuntimeTinyBlocks prelude (List.finRange _) initial.val
  ⟨⟨run.val,fun B i =>scatterRuntimeTinyBlocks_at prelude _ _ B (List.mem_finRange _) i⟩,
    initial.trace++run.trace⟩

 theorem buildRuntimeTinyRepresentatives_cost :
    (buildRuntimeTinyRepresentatives prelude).cost=
      computed.prepared.partition.size+5*computed.prepared.packing.arrays.inverse.size := by
  unfold buildRuntimeTinyRepresentatives
  simp only [Comp.cost,List.length_append]
  change (Comp.emitN .arrayWrite _ _).cost+(scatterRuntimeTinyBlocks prelude _ _).cost=_
  rw [Comp.emitN_cost,scatterRuntimeTinyBlocks_cost,List.length_finRange,←List.ofFn_eq_map,List.sum_ofFn,
    runtimeBlockGraph_sizes_sum]
  omega

end SSSP.Local
