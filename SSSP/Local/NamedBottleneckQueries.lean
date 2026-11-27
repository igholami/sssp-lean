import SSSP.Local.StoredLocalRadialConstruction

/-! A corridor scale name is the actual retained Kruskal LCA node identifier.
Its cached merge height is the key value; no attaining edge is chosen from an
existential height-origin theorem. The key universe has A+E nodes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def queryNamedBottleneck {n k : ℕ} (index : KruskalMergeIndex n k)
    (x y : Fin n) : Comp (Option (Fin k×ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (index.leaf x)) fun a =>
  Comp.bind (Comp.emit .arrayRead (index.leaf y)) fun b =>
  Comp.bind (index.queries.queryLCA a b) fun ancestor =>
  Comp.bind (Comp.emit .branch ancestor) fun selected =>
    match selected with
    | none =>Comp.emit .arrayWrite none
    | some node =>Comp.bind (Comp.emit .arrayRead (index.height node)) fun height =>
        Comp.emitN .arrayWrite 2 (some (node,height))

@[simp] theorem queryNamedBottleneck_val {n k : ℕ} (index : KruskalMergeIndex n k)
    (x y : Fin n) :
    (queryNamedBottleneck index x y).val=(index.forest.lca (index.leaf x) (index.leaf y)).map
      (fun node =>(node,index.height node)) := by
  simp only [queryNamedBottleneck,Comp.bind_val',Comp.emit_val,TreeQueryIndex.queryLCA_val]
  cases index.forest.lca (index.leaf x) (index.leaf y) <;> rfl

theorem queryNamedBottleneck_cost {n k : ℕ} (index : KruskalMergeIndex n k)
    (x y : Fin n) : (queryNamedBottleneck index x y).cost ≤ 20*treeQueryOverhead+6 := by
  have h:=index.queries.queryLCA_cost_le (index.leaf x) (index.leaf y)
  simp only [queryNamedBottleneck,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases (index.queries.queryLCA (index.leaf x) (index.leaf y)).val <;>
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost] <;> omega

noncomputable def queryOwnerBottleneckName {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} (input : StoredOwnerBottleneck D 1)
    (u v : Fin G.n) : Comp (Option (Fin input.size×ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (input.packedOwner u)) fun a =>
  Comp.bind (Comp.emit .arrayRead (input.packedOwner v)) fun b =>queryNamedBottleneck input.index a b

theorem queryOwnerBottleneckName_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} (input : StoredOwnerBottleneck D 1)
    (u v : Fin G.n) : (queryOwnerBottleneckName input u v).cost ≤ 20*treeQueryOverhead+8 := by
  have h:=queryNamedBottleneck_cost input.index (input.packedOwner u) (input.packedOwner v)
  simp only [queryOwnerBottleneckName,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  omega

theorem queryOwnerBottleneckName_found {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} (input : StoredOwnerBottleneck D 1)
    (u v : Fin G.n) (name : Fin input.size) (weight : ℝ)
    (h : (queryOwnerBottleneckName input u v).val=some (name,weight)) :
    input.index.height name=weight ∧weight=D.sigma (D.owner u) (D.owner v) := by
  change (queryNamedBottleneck input.index (input.packedOwner u) (input.packedOwner v)).val=_ at h
  rw [queryNamedBottleneck_val,Option.map_eq_some_iff] at h
  obtain ⟨node,hlca,he⟩:=h
  have hn : node=name :=congrArg Prod.fst he
  have hw : input.index.height node=weight :=congrArg Prod.snd he
  subst node
  refine ⟨hw,?_⟩
  have hs:=input.exact u v
  rw [KruskalMergeIndex.queryReal_val,KruskalMergeIndex.query_val,hlca] at hs
  simpa only [Nat.cast_one,one_pow,one_mul,WithTop.untopD_coe,hw] using hs

theorem queryOwnerBottleneckName_present {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} (input : StoredOwnerBottleneck D 1)
    (u v : Fin G.n) (hpos : 0<D.sigma (D.owner u) (D.owner v)) :
    (queryOwnerBottleneckName input u v).val.isSome=true := by
  change (queryNamedBottleneck input.index (input.packedOwner u) (input.packedOwner v)).val.isSome=true
  rw [queryNamedBottleneck_val]
  cases hlca : input.index.forest.lca (input.index.leaf (input.packedOwner u))
      (input.index.leaf (input.packedOwner v)) with
  | some node =>rfl
  | none =>
    have hs:=input.exact u v
    rw [KruskalMergeIndex.queryReal_val,KruskalMergeIndex.query_val,hlca] at hs
    have hz : (0 : ℝ)=D.sigma (D.owner u) (D.owner v) :=by simpa using hs
    exact False.elim ((ne_of_gt hpos) hz.symm)

noncomputable def queryMacroBottleneckName {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} (input : StoredOwnerBottleneck D 1)
    (edge : Fin G.m) : Comp (Option (Fin input.size×ℝ)) :=
  Comp.bind (Comp.emit .arrayRead (G.u edge)) fun u =>
  Comp.bind (Comp.emit .arrayRead (G.v edge)) fun v =>queryOwnerBottleneckName input u v

theorem queryMacroBottleneckName_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} {D : OwnerDecomp G T b} (input : StoredOwnerBottleneck D 1)
    (edge : Fin G.m) : (queryMacroBottleneckName input edge).cost ≤ 20*treeQueryOverhead+10 := by
  have h:=queryOwnerBottleneckName_cost input (G.u edge) (G.v edge)
  simp only [queryMacroBottleneckName,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  omega

end SSSP.Local
