import SSSP.Local.OwnerCorridorConstruction
import SSSP.Local.RetainedOwnerSeparator
import SSSP.Local.RetainedOwnerPivots
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical
noncomputable def buildRetainedOwnerCorridors (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (edgeSpec : edges.toFinset=T.edges) : Comp (OwnerCorridorData G T b) := by
  let selected := buildRetainedInitialSeparator G T b edges nodup edgeSpec
  let marks := selected.val.1
  have hne : marks ≠ [] := by
    intro he
    have hh := selected.val.2
    change marks.toFinset = markSetA0 G T b at hh
    rw [he] at hh
    exact (markSetA0_nonempty G T b).ne_empty hh.symm
  let rootRun := Comp.emit .arrayRead (marks.head hne)
  let r := rootRun.val
  have hr : r ∈ pivotSetA G T b := by
    apply markSetA0_subset_pivotSetA G T b
    rw [← selected.val.2]
    exact List.mem_toFinset.mpr (List.head_mem hne)
  have hrMark : r∈markSetA0 G T b := by
    rw [←selected.val.2]
    exact List.mem_toFinset.mpr (List.head_mem hne)
  let rooted := buildRetainedRootedEdgeTree T r edges nodup edgeSpec
  let pivots := buildRetainedOwnerPivots G T b edges nodup edgeSpec selected.val r hrMark rooted.val
  let order := buildParentOrder rooted.val.forest.parent rooted.val.forest.depth
    (fun v p hp => by have := rooted.val.forest.depth_parent v p hp; omega)
  let initial : Comp (CorridorSweepState G.n G.m) := Comp.emitN .arrayWrite (2 * G.n)
    {nearest := fun _ => r,maximum := fun _ => none,cuts := []}
  let result := corridorSweep G.toMultigraph rooted.val.forest.parent rooted.val.edge
    pivots.val.1 order.val.vertices initial.val
  have hp : rooted.val.forest.parent = treeParent T r :=
    congrArg (fun F : RootedTree G.n => F.parent) rooted.val.forest_eq
  have hpivot : pivots.val.1 = fun z => decide (z ∈ pivotSetA G T b) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using pivots.val.2 z
  have hf := corridorSweep_cutset_correct G T b r hr rooted.val.forest.parent
    rooted.val.edge pivots.val.1 hp rooted.val.edge_eq hpivot order.val initial.val rfl
  have hlen := corridorSweep_cuts_length G.toMultigraph rooted.val.forest.parent
    rooted.val.edge pivots.val.1 order.val.vertices initial.val
  have horder : order.val.vertices.length = G.n := by
    simpa only [List.length_finRange] using order.val.perm.length_eq
  change result.val.cuts.length ≤ 0 + order.val.vertices.length at hlen
  have hbound : result.val.cuts.length ≤ G.n := by omega
  have hroot : ∀ v, rooted.val.forest.parent v = none → pivots.val.1 v = true := by
    intro v hv
    rw [hp] at hv
    have he := (treeParent_eq_none_iff T r v).mp hv
    apply (pivots.val.2 v).mpr
    simpa only [he] using hr
  have hnd := order.val.perm.symm.nodup (List.nodup_finRange G.n)
  have hsort : order.val.vertices.Pairwise fun u v =>
      order.val.vertices.idxOf u < order.val.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  have hnearest : result.val.nearest = nearestMarkedAncestor rooted.val.forest pivots.val.1 := by
    apply corridorSweep_nearest_correct G.toMultigraph rooted.val.forest rooted.val.edge
      pivots.val.1 hroot (fun v => order.val.vertices.idxOf v) order.val.before
      order.val.vertices hsort initial.val
    intro v hv
    exact False.elim (hv (order.val.perm.mem_iff.mpr (List.mem_finRange v)))
  have hmaximum : result.val.maximum = corridorMaximumSpec G T r pivots.val.1 :=
    corridorSweep_maximum_spec G T b r hr rooted.val.forest.parent rooted.val.edge
      pivots.val.1 hp rooted.val.edge_eq hpivot order.val initial.val rfl
  exact { val := ⟨r,rooted.val,pivots.val.1,pivots.val.2,result.val.cuts,hf,hbound,result.val.nearest,result.val.maximum,hnearest,hmaximum,hr⟩
          trace := selected.trace ++ rootRun.trace ++ rooted.trace ++ pivots.trace ++
            order.trace ++ initial.trace ++ result.trace }


theorem buildRetainedOwnerCorridors_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (edgeSpec : edges.toFinset=T.edges) :
 (buildRetainedOwnerCorridors G T b edges nodup edgeSpec).cost≤500*G.n+50 := by
 let selected:=buildRetainedInitialSeparator G T b edges nodup edgeSpec
 have hne : selected.val.val≠[] := by
  intro he
  have hh:=selected.val.property
  rw [he] at hh
  exact (markSetA0_nonempty G T b).ne_empty hh.symm
 let r:=selected.val.val.head hne
 have hrMark : r∈markSetA0 G T b := by
  rw [←selected.val.property]
  exact List.mem_toFinset.mpr (List.head_mem hne)
 let rooted:=buildRetainedRootedEdgeTree T r edges nodup edgeSpec
 let pivots:=buildRetainedOwnerPivots G T b edges nodup edgeSpec selected.val r hrMark rooted.val
 let hd : ∀v p,rooted.val.forest.parent v=some p→ rooted.val.forest.depth p < rooted.val.forest.depth v :=
  fun v p hp=>by have hh:=rooted.val.forest.depth_parent v p hp;omega
 let order:=buildParentOrder rooted.val.forest.parent rooted.val.forest.depth hd
 let initial : Comp (CorridorSweepState G.n G.m):=Comp.emitN .arrayWrite (2*G.n)
  {nearest:=fun _=>r,maximum:=fun _=>none,cuts:=[]}
 let result:=corridorSweep G.toMultigraph rooted.val.forest.parent rooted.val.edge pivots.val.val order.val.vertices initial.val
 have hs:=buildRetainedInitialSeparator_cost G T b edges nodup edgeSpec
 have hl : selected.val.val.length≤G.n+1 := by
  change (buildRetainedInitialSeparator G T b edges nodup edgeSpec).val.val.length≤_
  rw [buildRetainedInitialSeparator_val]
  exact buildInitialSeparator_length G T b
 have hp:=buildRetainedOwnerPivots_cost G T b edges nodup edgeSpec selected.val hl r hrMark rooted.val
 have hr:=buildRetainedRootedEdgeTree_cost T r edges nodup edgeSpec
 have ho:=buildParentOrder_cost rooted.val.forest.parent rooted.val.forest.depth hd
 have hc:=corridorSweep_cost G.toMultigraph rooted.val.forest.parent rooted.val.edge pivots.val.val order.val.vertices initial.val
 have hlen : order.val.vertices.length=G.n := by simpa only [List.length_finRange] using order.val.perm.length_eq
 rw [hlen] at hc
 have hi : initial.cost=2*G.n := by simp [initial]
 change selected.cost≤_ at hs
 change pivots.cost≤_ at hp
 change rooted.cost≤_ at hr
 change order.cost≤_ at ho
 change result.cost≤_ at hc
 change (selected.trace++[Op.arrayRead]++rooted.trace++pivots.trace++order.trace++initial.trace++result.trace).length≤_
 simp only [List.length_append,List.length_singleton]
 change selected.cost+1+rooted.cost+pivots.cost+order.cost+initial.cost+result.cost≤_
 omega
end SSSP.Local
