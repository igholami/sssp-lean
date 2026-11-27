import SSSP.Local.OwnerPivotConstruction
import SSSP.Outer.RetainedRootedEdgeTree
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

noncomputable def buildRetainedTreeNetwork {G : Multigraph} (T : SpanningTree G)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 Comp (TreeSearchNetwork T) :=
 Comp.map (storedTreeNetwork T edges nodup selected) (buildEdgeSearchNetwork G edges)

theorem buildRetainedTreeNetwork_adj_perm {G : Multigraph} (T : SpanningTree G)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) (v : Fin G.n) :
 ((buildRetainedTreeNetwork T edges nodup selected).val.adj v).Perm
  ((buildTreeSearchNetwork T).val.adj v) := by
 have hp : edges.Perm T.edges.toList := by
  apply (List.perm_ext_iff_of_nodup nodup T.edges.nodup_toList).mpr
  intro e
  rw [←selected,Finset.mem_toList,List.mem_toFinset]
 change ((buildNeighborArrays G (buildIncidences G.u G.v edges).val (List.finRange G.n)).val v).Perm
  ((buildNeighborArrays G (buildIncidences G.u G.v T.edges.toList).val (List.finRange G.n)).val v)
 rw [buildNeighborArrays_val,buildNeighborArrays_val]
 simp only [List.mem_finRange,↓reduceIte,buildIncidences_val]
 exact (hp.filter _).map _

theorem buildRetainedTreeNetwork_cost {G : Multigraph} (T : SpanningTree G)
 (root : Fin G.n) (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges) :
 (buildRetainedTreeNetwork T edges nodup selected).cost≤21*G.n := by
 have hc := buildEdgeSearchNetwork_cost G edges
 have hl : edges.length=T.edges.card := by rw [←selected,List.toFinset_card_of_nodup nodup]
 have hn : 1≤G.n := by have hh:=root.isLt;omega
 have ht:=T.card_edges hn
 change (buildEdgeSearchNetwork G edges).cost≤_
 omega

noncomputable def buildRetainedOwnerPivots (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges)
 (marks : {xs : List (Fin G.n)//xs.toFinset=markSetA0 G T b})
 (root : Fin G.n) (hr : root∈markSetA0 G T b) (rooted : RootedEdgeTree T root) :
 Comp {flags : Fin G.n→Bool//∀v,flags v=true ↔v∈pivotSetA G T b} := by
 let marked:=buildMembershipFlags marks.val
 let steiner:=buildMarkedDescendants rooted.forest marked.val
 let network:=buildRetainedTreeNetwork T edges nodup selected
 let output:=pivotFlagLoop network.val.adj marked.val steiner.val (List.finRange G.n)
 have hm : marked.val=fun v=>decide (v∈markSetA0 G T b) := by
  rw [buildMembershipFlags_val]
  funext v
  congr 1
  exact propext (List.mem_toFinset.symm.trans (Iff.of_eq (congrArg (fun S : Finset (Fin G.n)=>v∈S) marks.property)))
 have hs : ∀v,steiner.val v=true ↔v∈steinerSet G T b := by
  dsimp only [steiner]
  rw [rooted.forest_eq,hm]
  exact buildMarkedDescendants_steiner G T b root hr
 have ho : ∀v,output.val v=true ↔v∈pivotSetA G T b := by
  intro v
  rw [pivotFlagLoop_val]
  simp only [List.mem_finRange,true_and,hm,decide_eq_true_eq,hs]
  have hc := countActiveNeighbors_steiner G T b steiner.val hs v
  rw [countActiveNeighbors_val] at hc
  have hp := (buildRetainedTreeNetwork_adj_perm T edges nodup selected v).filter steiner.val
  rw [hp.length_eq,hc]
  simp only [pivotSetA,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
 exact { val:=⟨output.val,ho⟩
         trace:=marked.trace++steiner.trace++network.trace++output.trace }

theorem buildRetainedOwnerPivots_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ)
 (edges : List (Fin G.m)) (nodup : edges.Nodup) (selected : edges.toFinset=T.edges)
 (marks : {xs : List (Fin G.n)//xs.toFinset=markSetA0 G T b}) (hlen : marks.val.length≤G.n+1)
 (root : Fin G.n) (hr : root∈markSetA0 G T b) (rooted : RootedEdgeTree T root) :
 (buildRetainedOwnerPivots G T b edges nodup selected marks root hr rooted).cost≤75*G.n+3 := by
 let marked:=buildMembershipFlags marks.val
 let steiner:=buildMarkedDescendants rooted.forest marked.val
 let network:=buildRetainedTreeNetwork T edges nodup selected
 let output:=pivotFlagLoop network.val.adj marked.val steiner.val (List.finRange G.n)
 have hm:=buildMembershipFlags_cost marks.val
 have hs:=buildMarkedDescendants_cost rooted.forest marked.val
 have hn:=buildRetainedTreeNetwork_cost T root edges nodup selected
 have ho:=pivotFlagLoop_cost network.val.adj marked.val steiner.val (List.finRange G.n)
 have hsum : ((List.finRange G.n).map fun v=>(network.val.adj v).length).sum≤2*T.edges.card := by
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  exact network.val.adj_size
 have ht:=T.card_edges G.n_pos
 simp only [List.length_finRange] at ho
 change marked.cost=_ at hm
 change steiner.cost≤_ at hs
 change network.cost≤_ at hn
 change output.cost≤_ at ho
 unfold buildRetainedOwnerPivots
 simp only [Comp.cost,List.length_append]
 change marked.cost+steiner.cost+network.cost+output.cost≤_
 omega
end SSSP.Local
