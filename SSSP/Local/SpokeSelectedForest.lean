import SSSP.Primitives.SpokeCompletionGraph
import SSSP.Primitives.MSTSelectionLength
import SSSP.Local.MSTThresholdConnectivity

/-! Execute an MST on the spoke completion and retain the original edge IDs.
Its weight-one edges span exactly the original graph's components. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {n m : ℕ}

def readSpokeOriginalEdges : List (Fin (m+n))→Comp (List (Fin m))
 | [] =>Comp.pure []
 | e::es =>
   let comparison := Comp.emit .wordCmp (decide (e.val<m))
   let branch := Comp.emit .branch comparison.val
   let tail := readSpokeOriginalEdges es
   let result := if h : branch.val=true then
       Comp.emit .arrayWrite ((⟨e.val,of_decide_eq_true h⟩ : Fin m)::tail.val)
     else Comp.pure tail.val
   {val:=result.val,trace:=comparison.trace++branch.trace++tail.trace++result.trace}

theorem readSpokeOriginalEdges_member (es : List (Fin (m+n))) (e : Fin m) :
 e∈(readSpokeOriginalEdges es).val ↔Fin.castAdd n e∈es := by
 induction es with
 | nil =>simp [readSpokeOriginalEdges]
 | cons a es ih =>
   by_cases ha : a.val<m
   · simp [readSpokeOriginalEdges,Comp.emit_val,ha,Comp.pure_val,ih,Fin.ext_iff]
   · have hne : e.val≠a.val := by intro h;have he:=e.isLt;omega
     simp [readSpokeOriginalEdges,Comp.emit_val,ha,Comp.pure_val,ih,Fin.ext_iff,hne]

theorem readSpokeOriginalEdges_length (es : List (Fin (m+n))) :
 (readSpokeOriginalEdges es).val.length≤es.length := by
 induction es with
 | nil =>rfl
 | cons a es ih =>
   by_cases ha : a.val<m <;>
     simp [readSpokeOriginalEdges,Comp.emit_val,ha,Comp.pure_val,List.length_cons] <;> omega

theorem readSpokeOriginalEdges_cost (es : List (Fin (m+n))) :
 (readSpokeOriginalEdges es).cost≤3*es.length := by
 induction es with
 | nil =>rfl
 | cons a es ih =>
   by_cases ha : a.val<m <;>
     simp [readSpokeOriginalEdges,ha,Comp.cost,Comp.emit,Comp.pure,List.length_cons] at * <;> omega

structure SpokeSelectedForest (src dst : Fin m→Fin n) where
 selection : MSTSelection (buildSpokeCompletionGraph src dst).val
   (buildSpokeCompletionGraph_connected src dst) (Nat.succ_pos n)
 ids : List (Fin m)
 member : ∀e,e∈ids ↔Fin.castAdd n e∈selection.tree.edges
 length_le : ids.length≤n

noncomputable def buildSpokeSelectedForest (src dst : Fin m→Fin n) : Comp (SpokeSelectedForest src dst) := by
 let graph := buildSpokeCompletionGraph src dst
 let selection := buildMSTSelection graph.val (buildSpokeCompletionGraph_connected src dst) (Nat.succ_pos n)
 let ids := readSpokeOriginalEdges selection.val.selected
 have hlen : selection.val.selected.length=n := by
   have hc := selection.val.selected_length
   change selection.val.selected.length+1=n+1 at hc
   omega
 have hmember : ∀e : Fin m,e∈ids.val ↔Fin.castAdd n e∈selection.val.tree.edges := by
   intro e
   change e∈(readSpokeOriginalEdges selection.val.selected).val ↔_
   apply (readSpokeOriginalEdges_member selection.val.selected e).trans
   exact selection.val.mem_selected _
 exact {
   val := ⟨selection.val,ids.val,hmember,(readSpokeOriginalEdges_length selection.val.selected).trans_eq hlen⟩
   trace := graph.trace++selection.trace++ids.trace }

attribute [local irreducible] buildMSTSelection

theorem buildSpokeSelectedForest_cost (src dst : Fin m→Fin n) :
 ((buildSpokeSelectedForest src dst).cost : ℝ)≤
  2048*((m : ℝ)+(n : ℝ)+1+(n+1 : ℕ)*tau (n+1)) := by
 let graph := buildSpokeCompletionGraph src dst
 let selection := buildMSTSelection graph.val (buildSpokeCompletionGraph_connected src dst) (Nat.succ_pos n)
 have hg := buildSpokeCompletionGraph_cost src dst
 have hm := buildMSTSelection_cost graph.val (buildSpokeCompletionGraph_connected src dst) (Nat.succ_pos n)
 have hi := readSpokeOriginalEdges_cost selection.val.selected
 have hc := selection.val.selected_length
 change selection.val.selected.length+1=n+1 at hc
 have hlen : selection.val.selected.length=n := by omega
 conv at hi =>rhs;rw [hlen]
 change (selection.cost : ℝ)≤2013*((m+n : ℕ)+(n+1 : ℕ)*tau (n+1)) at hm
 have hgR : (graph.cost : ℝ)≤(n : ℝ)+1+7*((m : ℝ)+n) := by exact_mod_cast hg
 have hiR : ((readSpokeOriginalEdges selection.val.selected).cost : ℝ)≤3*(n : ℝ) := by exact_mod_cast hi
 have he : (buildSpokeSelectedForest src dst).cost=graph.cost+selection.cost+(readSpokeOriginalEdges selection.val.selected).cost := by
   change (graph.trace++selection.trace++(readSpokeOriginalEdges selection.val.selected).trace).length=
     graph.cost+selection.cost+(readSpokeOriginalEdges selection.val.selected).cost
   simp only [Comp.cost,List.length_append]
 rw [he]
 generalize hgc : graph.cost=gc at hgR ⊢
 generalize hsc : selection.cost=sc at hm ⊢
 generalize hic : (readSpokeOriginalEdges selection.val.selected).cost=ic at hiR ⊢
 push_cast at hm ⊢
 nlinarith only [hgR,hiR,hm,(Nat.cast_nonneg m : (0 : ℝ)≤_), (Nat.cast_nonneg n : (0 : ℝ)≤_),(tau_pos (n+1)).le]
end SSSP.Local
