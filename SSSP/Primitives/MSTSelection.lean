import SSSP.Primitives.MST
import SSSP.Primitives.SelectedEdgeLists
set_option autoImplicit false
set_option maxHeartbeats 1000000
attribute [local irreducible] SSSP.Primitives.growthPass SSSP.Primitives.buildMSTLimits
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

private theorem mstSelectionTree_ext {G : Multigraph} (a b : SpanningTree G)
 (h : a.edges=b.edges) : a=b := by
 cases a with
 | mk ea ca aa =>
   cases b with
   | mk eb cb ab =>
     cases h
     rfl

structure MSTSelection (G : Multigraph) (hconn : ∀x y : Fin G.n,G.Reachable x y) (hn : 1≤G.n) where
 tree : SpanningTree G
 tree_eq : tree=(buildMST G hconn hn).val
 selected : List (Fin G.m)
 selected_nodup : selected.Nodup
 selected_spec : selected.toFinset=tree.edges
 flags : Fin G.m → Bool
 flags_spec : ∀e,flags e=true ↔ e∈tree.edges

noncomputable def buildMSTSelection (G : Multigraph) (hconn : ∀x y : Fin G.n,G.Reachable x y) (hn : 1≤G.n) :
 Comp (MSTSelection G hconn hn) := by
 let Q0 := QuotientGraph.ofGraph G hconn hn
 let limits := buildMSTLimits G.n
 let B1 : ℕ := limits.val.B1
 let B2 : ℕ := limits.val.B2
 let c1 := growthPass Q0 (some B1)
 let c2 := growthPass c1.val.2 (some B2)
 let c3 := growthPass c2.val.2 none
 let m1 := mapEdgeOrigins Q0.origEdge c1.val.1
 let m2 := mapEdgeOrigins c1.val.2.origEdge c2.val.1
 let m3 := mapEdgeOrigins c2.val.2.origEdge c3.val.1
 let selection := buildSelectedEdgeLists [m1.val,m2.val,m3.val]
 have hs : selection.val.ids.toFinset=(buildMST G hconn hn).val.edges := by
   have h1 := (growthPass_spec Q0 hconn hn (some B1)).2.2.1
   have h2 := (growthPass_spec c1.val.2 hconn hn (some B2)).2.2.1
   have h3 := (growthPass_spec c2.val.2 hconn hn none).2.2.1
   ext e
   rw [List.mem_toFinset,selection.val.member]
   change e∈[m1.val,m2.val,m3.val].flatten ↔ e∈c3.val.2.contracted
   rw [h3,h2,h1]
   have h0 : Q0.contracted=∅ := rfl
   rw [h0]
   simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append,
     m1,m2,m3,mapEdgeOrigins_val,List.mem_map,Finset.mem_union,Finset.mem_image,List.mem_toFinset,
     Finset.notMem_empty,false_or]
   change ((∃a∈c1.val.1,Q0.origEdge a=e) ∨ (∃a∈c2.val.1,c1.val.2.origEdge a=e) ∨
     (∃a∈c3.val.1,c2.val.2.origEdge a=e)) ↔
     (((∃a∈c1.val.1,Q0.origEdge a=e) ∨ (∃a∈c2.val.1,c1.val.2.origEdge a=e)) ∨
       (∃a∈c3.val.1,c2.val.2.origEdge a=e))
   exact or_assoc.symm
 let actualSet : Finset (Fin G.m) := ⟨(selection.val.ids : Multiset (Fin G.m)),selection.val.nodup⟩
 have hset : actualSet=(buildMST G hconn hn).val.edges := by
   apply Eq.trans _ hs
   ext e
   exact List.mem_toFinset.symm
 let tree : SpanningTree G := {
   edges := actualSet
   connected := by rw [hset]; exact (buildMST G hconn hn).val.connected
   acyclic := by rw [hset]; exact (buildMST G hconn hn).val.acyclic
 }
 have htree : tree=(buildMST G hconn hn).val := by
   exact mstSelectionTree_ext tree _ hset
 let result : MSTSelection G hconn hn := {
   tree := tree
   tree_eq := htree
   selected := selection.val.ids
   selected_nodup := selection.val.nodup
   selected_spec := hs.trans hset.symm
   flags := selection.val.flags
   flags_spec := fun e=>by
     rw [selection.val.flag_member]
     have hm := selection.val.member e
     rw [← hm,← List.mem_toFinset,hs]
     change e∈(buildMST G hconn hn).val.edges ↔ e∈actualSet
     rw [hset]
 }
 exact {val := result,trace := limits.trace++c1.trace++c2.trace++c3.trace++m1.trace++m2.trace++m3.trace++selection.trace}

theorem buildMSTSelection_cost_extra (G : Multigraph)
 (hconn : ∀x y : Fin G.n,G.Reachable x y) (hn : 1≤G.n) :
 (buildMSTSelection G hconn hn).cost≤(buildMST G hconn hn).cost+13*G.m := by
 let Q0 := QuotientGraph.ofGraph G hconn hn
 let limits := buildMSTLimits G.n
 let B1 : ℕ := limits.val.B1
 let B2 : ℕ := limits.val.B2
 let c1 := growthPass Q0 (some B1)
 let c2 := growthPass c1.val.2 (some B2)
 let c3 := growthPass c2.val.2 none
 let m1 := mapEdgeOrigins Q0.origEdge c1.val.1
 let m2 := mapEdgeOrigins c1.val.2.origEdge c2.val.1
 let m3 := mapEdgeOrigins c2.val.2.origEdge c3.val.1
 let selection := buildSelectedEdgeLists [m1.val,m2.val,m3.val]
 have h1 := growthPass_spec Q0 hconn hn (some B1)
 have h2 := growthPass_spec c1.val.2 hconn hn (some B2)
 have h3 := growthPass_spec c2.val.2 hconn hn none
 have hm1 : c1.val.2.H.m≤G.m := h1.2.2.2.1
 have hm2 : c2.val.2.H.m≤G.m := h2.2.2.2.1.trans hm1
 have hl1 : c1.val.1.length≤G.m := by
   have h : c1.val.1.length≤Q0.H.m := by simpa only [Fintype.card_fin] using h1.2.1.length_le_card
   change c1.val.1.length≤G.m at h
   exact h
 have hl2 : c2.val.1.length≤G.m := by
   have h : c2.val.1.length≤c1.val.2.H.m := by simpa only [Fintype.card_fin] using h2.2.1.length_le_card
   exact h.trans hm1
 have hl3 : c3.val.1.length≤G.m := by
   have h : c3.val.1.length≤c2.val.2.H.m := by simpa only [Fintype.card_fin] using h3.2.1.length_le_card
   exact h.trans hm2
 have hs := buildSelectedEdgeLists_cost [m1.val,m2.val,m3.val]
 change selection.cost≤4*G.m+_ at hs
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
 have hlen1 : m1.val.length=c1.val.1.length := by simp [m1]
 have hlen2 : m2.val.length=c2.val.1.length := by simp [m2]
 have hlen3 : m3.val.length=c3.val.1.length := by simp [m3]
 rw [hlen1,hlen2,hlen3] at hs
 have hc : (buildMST G hconn hn).cost=limits.cost+c1.cost+c2.cost+c3.cost := by
   unfold buildMST
   change (limits.trace++c1.trace++c2.trace++c3.trace).length=_
   simp only [List.length_append]
   rfl
 unfold buildMSTSelection
 change (limits.trace++c1.trace++c2.trace++c3.trace++m1.trace++m2.trace++m3.trace++selection.trace).length≤_
 simp only [List.length_append]
 change limits.cost+c1.cost+c2.cost+c3.cost+m1.cost+m2.cost+m3.cost+selection.cost≤_
 have hc1 : m1.cost=2*c1.val.1.length := mapEdgeOrigins_cost _ _
 have hc2 : m2.cost=2*c2.val.1.length := mapEdgeOrigins_cost _ _
 have hc3 : m3.cost=2*c3.val.1.length := mapEdgeOrigins_cost _ _
 omega

theorem buildMSTSelection_cost (G : Multigraph)
 (hconn : ∀x y : Fin G.n,G.Reachable x y) (hn : 1≤G.n) :
 ((buildMSTSelection G hconn hn).cost : ℝ)≤2013*((G.m : ℝ)+G.n*tau G.n) := by
 have hs : ((buildMSTSelection G hconn hn).cost : ℝ)≤(buildMST G hconn hn).cost+13*G.m := by
   exact_mod_cast buildMSTSelection_cost_extra G hconn hn
 have hc := buildMST_cost G hconn hn
 have ht : (0:ℝ)≤(G.n : ℝ)*tau G.n := mul_nonneg (Nat.cast_nonneg _) (tau_pos _).le
 linarith

end SSSP.Primitives
