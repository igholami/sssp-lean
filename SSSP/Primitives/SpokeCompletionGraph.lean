import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.MSTSelection

/-! Complete a stored undirected graph by a new vertex and unit higher-weight
spokes. The original edges have weight one and the new spokes weight two. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {n m : ℕ}

def spokeSource (src : Fin m→Fin n) (e : Fin (m+n)) : Fin (n+1) :=
 if h : e.val<m then (src ⟨e.val,h⟩).castSucc else Fin.last n

def spokeTarget (dst : Fin m→Fin n) (e : Fin (m+n)) : Fin (n+1) :=
 if h : e.val<m then (dst ⟨e.val,h⟩).castSucc else (⟨e.val-m,by omega⟩ : Fin n).castSucc

def spokeWeight (e : Fin (m+n)) : ℝ := if e.val<m then 1 else 2

private theorem spokeIncidenceTotal {n m : ℕ} (source target : Fin m→Fin n) :
 (∑v : Fin n,((List.finRange m).filter (fun e =>decide (source e=v ∨target e=v))).length)≤2*m := by
 have h : ∀edges : List (Fin m),
  (∑v : Fin n,(edges.filter (fun e =>decide (source e=v ∨target e=v))).length)≤2*edges.length := by
   intro edges
   induction edges with
   | nil =>simp
   | cons e es ih =>
     have he : ∀v : Fin n,
       ((e::es).filter (fun j =>decide (source j=v ∨target j=v))).length=
       (if source e=v ∨target e=v then 1 else 0)+(es.filter (fun j =>decide (source j=v ∨target j=v))).length := by
       intro v;by_cases hv : source e=v ∨target e=v <;> simp [hv,Nat.add_comm]
     simp only [he,Finset.sum_add_distrib,List.length_cons]
     have hh : (∑v : Fin n,if source e=v ∨target e=v then 1 else 0)≤2 := by
       calc _ ≤∑v : Fin n,((if source e=v then 1 else 0)+(if target e=v then 1 else 0)) := by
              apply Finset.sum_le_sum;intro v _;split_ifs <;> omega
            _ =2 := by rw [Finset.sum_add_distrib];simp
     omega
 simpa only [List.length_finRange] using h (List.finRange m)

def buildSpokeCompletionGraph (src dst : Fin m→Fin n) : Comp Multigraph :=
 let source := spokeSource src
 let target := spokeTarget dst
 let adjacency := buildIncidences source target (List.finRange (m+n))
 { val := {
     n := n+1
     m := m+n
     u := source
     v := target
     w := spokeWeight (n:=n) (m:=m)
     w_nonneg := fun e=>by unfold spokeWeight;split_ifs <;> norm_num
     adj := adjacency.val
     adj_mem := by
       intro v e
       rw [buildIncidences_val]
       simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
     adj_nodup := by
       intro v
       rw [buildIncidences_val]
       exact (List.nodup_finRange _).filter _
     adj_sum_len := by
       simp only [adjacency,buildIncidences_val]
       exact spokeIncidenceTotal source target }
   trace := adjacency.trace }

theorem buildSpokeCompletionGraph_cost (src dst : Fin m→Fin n) :
 (buildSpokeCompletionGraph src dst).cost≤n+1+7*(m+n) := by
 change (buildIncidences (spokeSource src) (spokeTarget dst) (List.finRange (m+n))).cost≤_
 simpa only [List.length_finRange] using
  buildIncidences_cost (spokeSource src) (spokeTarget dst) (List.finRange (m+n))

theorem buildSpokeCompletionGraph_connected (src dst : Fin m→Fin n) :
 ∀x y,(buildSpokeCompletionGraph src dst).val.Reachable x y := by
 let G := (buildSpokeCompletionGraph src dst).val
 have hs : ∀v : Fin (n+1),G.Reachable v (Fin.last n) := by
  intro v
  by_cases hv : v.val<n
  · let e : Fin (m+n) := ⟨m+v.val,by omega⟩
    have he : G.EdgeStep v (Fin.last n) e := by
      apply Or.inr
      constructor
      · change spokeSource src e=Fin.last n
        simp [spokeSource,e]
      · change spokeTarget dst e=v
        apply Fin.ext
        simp [spokeTarget,e]
    exact ⟨.cons e he (.nil _)⟩
  · have he : v=Fin.last n := Fin.ext (by change v.val=n;have hh:=v.isLt;omega)
    subst v
    exact G.reachable_refl _
 intro x y
 exact G.reachable_trans (hs x) (G.reachable_symm (hs y))
end SSSP.Primitives
