import SSSP.Local.RuntimeTreeBlockStoredGraph
import SSSP.Local.LocalBlockClosure

/-! Proof-only certification of the actual stored block graphs. Data fields
retain the returned graph and member arrays; canonical block IDs are absent. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)
  (partition : RuntimeBlockPartition P index) (data : RuntimeMemberData partition.stateBlock)
  (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)
  (B : Fin partition.size)

 theorem runtimeStoredGraph_size (stored : RuntimeStoredBlockGraph P index partition data arcs B) :
    stored.graph.n=(data.members B).size := by rw [stored.graph_eq]; rfl

 def runtimeStoredMemberEmbed (stored : RuntimeStoredBlockGraph P index partition data arcs B)
    (i : Fin stored.graph.n) : Fin n :=
  runtimeBlockMemberEmbed P index partition data B (Fin.cast (runtimeStoredGraph_size P index partition data arcs B stored) i)

 theorem runtimeStoredMemberEmbed_injective (stored : RuntimeStoredBlockGraph P index partition data arcs B) :
    Function.Injective (runtimeStoredMemberEmbed P index partition data arcs B stored) := by
  intro i j he
  apply Fin.ext
  have hh := (runtimeBlockMemberEmbed_injective P index partition data B) he
  exact congrArg (fun k : Fin (data.members B).size=>k.val) hh

 theorem runtimeStoredMemberEmbed_range (stored : RuntimeStoredBlockGraph P index partition data arcs B) (v : Fin n) :
    partition.stateBlock v=B ↔ ∃i,runtimeStoredMemberEmbed P index partition data arcs B stored i=v := by
  rw [runtimeBlockMemberEmbed_range P index partition data B]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨Fin.cast (runtimeStoredGraph_size P index partition data arcs B stored).symm i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨Fin.cast (runtimeStoredGraph_size P index partition data arcs B stored) i,hi⟩

include ha in
 theorem runtimeStoredGraph_local_arc (stored : RuntimeStoredBlockGraph P index partition data arcs B)
    (i j : Fin stored.graph.n) (edge : Fin stored.graph.m) (hstep : stored.graph.EdgeStep i j edge) :
    (runtimeStoredMemberEmbed P index partition data arcs B stored j,stored.graph.w edge)∈
      (radialMacroFreeGraph P index arcs).adj (runtimeStoredMemberEmbed P index partition data arcs B stored i) := by
  rcases stored with ⟨edges,graph,hgraph,values⟩
  subst graph
  change (edges[edge.val].source=i ∧ edges[edge.val].target=j) ∨
    (edges[edge.val].source=j ∧ edges[edge.val].target=i) at hstep
  have hm : ((data.members B)[edges[edge.val].source.val],(data.members B)[edges[edge.val].target.val],
      edges[edge.val].weight)∈(buildRuntimeInternalBuckets P index partition.stateBlock arcs).val B := by
    rw [← values]
    have he : edge.val<edges.size := edge.isLt
    exact List.mem_map.mpr ⟨edges[edge.val],List.getElem_mem (by simpa only [Array.length_toList] using he),rfl⟩
  obtain ⟨x,y,e,he,_,hx,hy,hw⟩ := (buildRuntimeInternalBuckets_mem P index partition.stateBlock arcs B _ _ _).mp hm
  have hp := (ha x y _).mp he
  have hfields : ((data.members B)[edges[edge.val].source.val],(data.members B)[edges[edge.val].target.val],
      edges[edge.val].weight)=(index x,index y,G.w e) := Prod.ext hx (Prod.ext hy hw)
  have hreverse : ((data.members B)[edges[edge.val].target.val],(data.members B)[edges[edge.val].source.val],
      edges[edge.val].weight)=(index y,index x,G.w e) := Prod.ext hy (Prod.ext hx hw)
  rcases hstep with ⟨hi,hj⟩|⟨hj,hi⟩
  · subst i; subst j
    have hArc := (radialMacroFreeGraph_mem P index arcs ha x y (G.w e)).mpr ⟨.intrastate e,hp,rfl,rfl⟩
    change ((data.members B)[edges[edge.val].target.val],edges[edge.val].weight)∈
      (radialMacroFreeGraph P index arcs).adj ((data.members B)[edges[edge.val].source.val])
    exact Eq.mpr (congrArg (fun r : Fin n × Fin n × ℝ=>(r.2.1,r.2.2)∈
      (radialMacroFreeGraph P index arcs).adj r.1) hfields) hArc
  · subst i; subst j
    have hArc := (radialMacroFreeGraph_mem P index arcs ha y x (G.w e)).mpr
      ⟨.intrastate e,P.hasArc_intrastate_symm hp,rfl,rfl⟩
    change ((data.members B)[edges[edge.val].source.val],edges[edge.val].weight)∈
      (radialMacroFreeGraph P index arcs).adj ((data.members B)[edges[edge.val].target.val])
    exact Eq.mpr (congrArg (fun r : Fin n × Fin n × ℝ=>(r.2.1,r.2.2)∈
      (radialMacroFreeGraph P index arcs).adj r.1) hreverse) hArc

include ha in
 theorem runtimeStoredGraph_internal_arc (stored : RuntimeStoredBlockGraph P index partition data arcs B)
    (u v : Fin n) (w : ℝ) (hu : partition.stateBlock u=B) (hv : partition.stateBlock v=B)
    (he : (v,w)∈(radialMacroFreeGraph P index arcs).adj u) :
    ∃i j edge,runtimeStoredMemberEmbed P index partition data arcs B stored i=u ∧
      runtimeStoredMemberEmbed P index partition data arcs B stored j=v ∧
      stored.graph.EdgeStep i j edge ∧ stored.graph.w edge=w := by
  rcases stored with ⟨edges,graph,hgraph,values⟩
  subst graph
  have he' := (radialMacroFreeGraph_mem P index arcs ha (index.symm u) (index.symm v) w).mp
    (Eq.mpr (congrArg₂ (fun (a b : Fin n)=>(b,w)∈(radialMacroFreeGraph P index arcs).adj a)
      (index.apply_symm_apply u) (index.apply_symm_apply v)) he)
  obtain ⟨kind,hkind,hfree,hweight⟩ := he'
  have hs : P.InSameBlock (index.symm u) (index.symm v) := (partition.same_iff _ _).mp (by
    simpa only [index.apply_symm_apply] using hu.trans hv.symm)
  obtain ⟨e,hk⟩ := radialInternal_macroFree_kind P hkind hfree hs
  subst kind
  change w=G.w e at hweight
  have hm : (u,v,w)∈(buildRuntimeInternalBuckets P index partition.stateBlock arcs).val B :=
    (buildRuntimeInternalBuckets_mem P index partition.stateBlock arcs B u v w).mpr
      ⟨index.symm u,index.symm v,e,(ha _ _ _).mpr hkind,
        by simpa only [index.apply_symm_apply] using hu.symm,
        (index.apply_symm_apply u).symm,(index.apply_symm_apply v).symm,hweight⟩
  rw [← values,List.mem_map] at hm
  obtain ⟨record,hm,hfields⟩ := hm
  have hx := congrArg Prod.fst hfields
  have hy := congrArg (fun r : Fin n × Fin n × ℝ=>r.2.1) hfields
  have hw := congrArg (fun r : Fin n × Fin n × ℝ=>r.2.2) hfields
  obtain ⟨position,hpos,hget⟩ := List.getElem_of_mem hm
  let edge : Fin edges.size := ⟨position,by simpa only [Array.length_toList] using hpos⟩
  have hget' : edges[edge.val]=record := by simpa only [Array.getElem_toList] using hget
  refine ⟨record.source,record.target,edge,hx,hy,?_,?_⟩
  · left
    change edges[edge.val].source=record.source ∧ edges[edge.val].target=record.target
    rw [hget']
    exact ⟨rfl,rfl⟩
  · change edges[edge.val].weight=w
    rw [hget']
    exact hw

include ha in
 theorem runtimeStoredGraph_connected (stored : RuntimeStoredBlockGraph P index partition data arcs B) :
    ∀i j,stored.graph.Reachable i j := by
  let embed := runtimeStoredMemberEmbed P index partition data arcs B stored
  have hinj := runtimeStoredMemberEmbed_injective P index partition data arcs B stored
  have hregion : ∀i,partition.stateBlock (embed i)=B := fun i=>
    (runtimeStoredMemberEmbed_range P index partition data arcs B stored _).mpr ⟨i,rfl⟩
  have hreach : ∀ {x y : StateVertex P},P.InSameBlock x y →
      ∀i j,embed i=index x → embed j=index y → stored.graph.Reachable i j := by
    intro x y h
    induction h with
    | refl =>
      intro i j hi hj
      have hh : i=j := hinj (hi.trans hj.symm)
      subst j
      exact stored.graph.reachable_refl i
    | @tail b c hab hbc ih =>
      intro i j hi hj
      obtain ⟨e,he⟩ := hbc
      have hxB : partition.stateBlock (index x)=B := hi ▸ hregion i
      have hbB : partition.stateBlock (index b)=B :=
        ((partition.same_iff x b).mpr hab).symm.trans hxB
      have hcB : partition.stateBlock (index c)=B := hj ▸ hregion j
      obtain ⟨middle,hmiddle⟩ :=
        (runtimeStoredMemberEmbed_range P index partition data arcs B stored (index b)).mp hbB
      have leftPath := ih i middle hi hmiddle
      have hedge := (radialMacroFreeGraph_mem P index arcs ha b c (G.w e)).mpr ⟨.intrastate e,he,rfl,rfl⟩
      obtain ⟨a1,a2,edge,h1,h2,hstep,_⟩ := runtimeStoredGraph_internal_arc P index partition data arcs ha B stored
        (index b) (index c) (G.w e) hbB hcB hedge
      have h1' : a1=middle := hinj (h1.trans hmiddle.symm)
      have h2' : a2=j := hinj (h2.trans hj.symm)
      subst a1; subst a2
      exact stored.graph.reachable_trans leftPath ⟨.cons edge hstep (.nil j)⟩
  intro i j
  have hs : P.InSameBlock (index.symm (embed i)) (index.symm (embed j)) := (partition.same_iff _ _).mp (by
    simpa only [index.apply_symm_apply] using (hregion i).trans (hregion j).symm)
  exact hreach hs i j (index.apply_symm_apply _).symm (index.apply_symm_apply _).symm

noncomputable def certifyRuntimeBlockInput
    (stored : RuntimeStoredBlockGraph P index partition data arcs B) :
    RuntimeTreeBlockInput P index partition arcs B where
  graph := stored.graph
  root := ⟨0,by
    rw [runtimeStoredGraph_size P index partition data arcs B stored]
    exact runtimeBlockMember_size_pos P index partition data B⟩
  embed := runtimeStoredMemberEmbed P index partition data arcs B stored
  injective := runtimeStoredMemberEmbed_injective P index partition data arcs B stored
  range_iff := runtimeStoredMemberEmbed_range P index partition data arcs B stored
  local_arc := runtimeStoredGraph_local_arc P index partition data arcs ha B stored
  internal_arc := runtimeStoredGraph_internal_arc P index partition data arcs ha B stored
  connected := runtimeStoredGraph_connected P index partition data arcs ha B stored

end SSSP.Local
