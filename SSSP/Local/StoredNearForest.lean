import SSSP.Local.StoredNearComponents
import SSSP.Local.NativeShellTreeBound
import SSSP.Primitives.EdgeSearchNetwork
import SSSP.Primitives.RankedForestConstruction

/-! Search near components from computed minimum-coordinate seeds, then store
the returned parent forest and its computed depths. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {input : StoredRadialCoordinateInput P}
  (data : StoredNearComponents P input)

def copyNearMinimumSeeds : List (Fin G.n) → Comp (List (Fin G.n))
  | [] => Comp.pure []
  | c::rest => Comp.bind (Comp.emitN .arrayRead 2 (data.minimum c).seed) fun seed =>
      Comp.bind (copyNearMinimumSeeds rest) fun tail => Comp.emit .arrayWrite (seed::tail)

theorem copyNearMinimumSeeds_val (cs : List (Fin G.n)) :
    (copyNearMinimumSeeds P data cs).val=cs.map (fun c => (data.minimum c).seed) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [copyNearMinimumSeeds,Comp.bind_val',Comp.emitN_val,Comp.emit_val,ih,List.map_cons]

theorem copyNearMinimumSeeds_cost (cs : List (Fin G.n)) :
    (copyNearMinimumSeeds P data cs).cost=3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [copyNearMinimumSeeds,Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,ih,List.length_cons];omega

structure StoredNearForest where
  forest : RootedForest G.n
  parent_near : ∀v p,forest.parent v=some p → ∃e : Fin G.m,
    P.isNearRadial e=true ∧ G.toMultigraph.EdgeStep v p e
  root_anchor : ∀v,forest.parent v=none → P.coord v=P.compAnchor v

noncomputable def buildStoredNearForest : Comp (StoredNearForest P) := by
  let seeds := copyNearMinimumSeeds P data data.components.representatives
  let network := buildEdgeSearchNetwork G.toMultigraph data.edges
  let search := seededForest network.val.graph seeds.val
  have hcover : ∀v,∃seed∈seeds.val,network.val.graph.Reachable seed v := by
    intro v
    let c := data.components.representative v
    let seed := (data.minimum c).seed
    have hc : c∈data.components.representatives := data.components.representative_mem v
    have hfixed : data.components.representative c=c := (data.components.representatives_mem c).mp hc
    have hs := data.minimum_properties c
    have hkey : data.components.representative seed=data.components.representative v := hs.2.1.trans hfixed
    refine ⟨seed,?_,network.val.reachable_of_reachableIn ((data.components.same_iff seed v).mp hkey)⟩
    rw [copyNearMinimumSeeds_val]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  have hall : ∀v,search.val.visited v=true := seededForest_allVisited network.val.graph seeds.val hcover
  have hroot := (seededForest_spec network.val.graph seeds.val).2.2.1
  have hranks := (seededForest_spec network.val.graph seeds.val).2.2.2.2.2.1
  -- This witness is used only to certify acyclicity. The depth construction
  -- traverses the actual parent array; it does not read the witness as data.
  let rank := hranks.choose
  have hrank := hranks.choose_spec
  let forest := buildRankedForest search.val.parent rank (fun v p hp => (hrank v p hp).2)
  have hp : ∀v p,forest.val.parent v=some p → ∃e : Fin G.m,
      P.isNearRadial e=true ∧ G.toMultigraph.EdgeStep v p e := by
    intro v p h
    have he := (hrank v p h).1
    obtain ⟨e,hm,hs⟩ := (network.val.adj_mem p v).mp he
    exact ⟨e,(data.edges_spec e).mp hm,G.toMultigraph.edgeStep_symm hs⟩
  have hr : ∀v,forest.val.parent v=none → P.coord v=P.compAnchor v := by
    intro v hv
    have hs := hroot v (hall v) hv
    rw [copyNearMinimumSeeds_val] at hs
    obtain ⟨c,_,he⟩ := List.mem_map.mp hs
    rw [← he]
    exact data.seed_anchor c
  exact
    { val := {forest:=forest.val,parent_near:=hp,root_anchor:=hr}
      trace := seeds.trace++network.trace++search.trace++forest.trace }

theorem buildStoredNearForest_cost :
    (buildStoredNearForest P data).cost≤43*G.n+27*data.edges.length+1 := by
  let seeds := copyNearMinimumSeeds P data data.components.representatives
  let network := buildEdgeSearchNetwork G.toMultigraph data.edges
  let search := seededForest network.val.graph seeds.val
  have hs := copyNearMinimumSeeds_cost P data data.components.representatives
  have hn := buildEdgeSearchNetwork_cost G.toMultigraph data.edges
  have hc := (seededForest_spec network.val.graph seeds.val).2.2.2.2.2.2
  have hlen : data.components.representatives.length≤G.n := by
    simpa only [Fintype.card_fin] using data.components.representatives_nodup.length_le_card
  have hseeds : seeds.val.length=data.components.representatives.length := by
    rw [copyNearMinimumSeeds_val,List.length_map]
  change search.cost≤8*G.n+seeds.val.length+5*(2*data.edges.length) at hc
  rw [hseeds] at hc
  unfold buildStoredNearForest
  simp only [Comp.cost,List.length_append]
  change seeds.cost+network.cost+search.cost+(buildRankedForest _ _ _).cost≤_
  calc
    _ ≤ seeds.cost+network.cost+search.cost+(27*G.n+1) :=
      Nat.add_le_add_left (buildRankedForest_cost _ _ _) _
    _ ≤ _ := by
      change seeds.cost=3*data.components.representatives.length at hs
      change network.cost≤4*G.n+17*data.edges.length at hn
      omega

variable {P}

theorem StoredNearForest.component_parent (near : StoredNearForest P)
    (v p : Fin G.n) (hp : near.forest.parent v=some p) :
    data.components.representative p=data.components.representative v := by
  obtain ⟨e,hnear,hstep⟩ := near.parent_near v p hp
  apply (data.components.same_iff p v).mpr
  exact reachableIn_of_edge (List.mem_toFinset.mpr ((data.edges_spec e).mpr hnear))
    (G.toMultigraph.edgeStep_symm hstep)

theorem StoredNearComponents.member_size_card (c : Fin G.n) :
    (data.members.members c).size=(Finset.univ.filter (fun v : Fin G.n => data.components.representative v=c)).card := by
  have he : (data.members.members c).toList.toFinset=
      Finset.univ.filter (fun v : Fin G.n => data.components.representative v=c) := by
    ext v
    simp only [List.mem_toFinset,data.members.member_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← he,List.toFinset_card_of_nodup (data.members.nodup c),Array.length_toList]

theorem StoredNearForest.depth_component (near : StoredNearForest P) (v : Fin G.n) :
    near.forest.depth v<(data.members.members (data.components.representative v)).size := by
  rw [data.member_size_card]
  exact component_depth_lt_card near.forest data.components.representative
    (StoredNearForest.component_parent data near) v

end SSSP.Local
