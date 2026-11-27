import SSSP.Outer.StoredZeroComponents
import SSSP.Primitives.LinearGraphComponents

/-! The paper's linear zero-component stage, returning the same stored least-ID
representative interface as the older union-find construction. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def buildLinearStoredZeroComponents (G : Multigraph) : Comp (StoredZeroComponents G) :=
  let edges:=filterStoredZeroEdges G (List.finRange G.m)
  let components:=buildLinearGraphComponentData G edges.val
  have he : ∀e,e∈edges.val ↔ G.w e=0 := by
    intro e
    simp only [edges,filterStoredZeroEdges_val,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  { val:={
      representative:=components.val.representative
      representatives:=components.val.representatives
      nodup:=components.val.representatives_nodup
      member_iff:=components.val.representatives_mem
      representative_mem:=components.val.representative_mem
      related:=fun v=>(zeroEdges_reachable_iff G edges.val he v _).mp (components.val.related v)
      same_iff:=fun u v=>(components.val.same_iff u v).trans (zeroEdges_reachable_iff G edges.val he u v)
      least:=fun u v h=>components.val.least u v ((zeroEdges_reachable_iff G edges.val he u v).mpr h) }
    trace:=edges.trace++components.trace }

 theorem buildLinearStoredZeroComponents_cost (G : Multigraph) :
    (buildLinearStoredZeroComponents G).cost≤34*G.n+27*G.m := by
  let edges:=filterStoredZeroEdges G (List.finRange G.m)
  have he:=filterStoredZeroEdges_cost G (List.finRange G.m)
  simp only [List.length_finRange] at he
  change edges.cost≤4*G.m at he
  have hl : edges.val.length≤G.m := by
    rw [filterStoredZeroEdges_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=G.m))
  have hc:=buildLinearGraphComponentData_cost G edges.val
  simp only [buildLinearStoredZeroComponents,Comp.cost,List.length_append]
  change edges.cost+(buildLinearGraphComponentData G edges.val).cost≤_
  omega
 theorem buildLinearStoredZeroComponents_cost_compat (G : Multigraph) (_hn : 1≤G.n) :
    ((buildLinearStoredZeroComponents G).cost:ℝ)≤124*(G.m:ℝ)+120*(G.n:ℝ)*tau G.n := by
  have h:=buildLinearStoredZeroComponents_cost G
  have hr : ((buildLinearStoredZeroComponents G).cost:ℝ)≤34*(G.n:ℝ)+27*(G.m:ℝ) := by exact_mod_cast h
  have ht:=tau_ge_two G.n
  have hn0 : 0≤(G.n:ℝ) := Nat.cast_nonneg _
  have hm0 : 0≤(G.m:ℝ) := Nat.cast_nonneg _
  have hscaled:=mul_le_mul_of_nonneg_left ht hn0
  nlinarith
end SSSP.Outer
