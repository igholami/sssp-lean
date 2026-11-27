import SSSP.Routing.BandQuotients
import SSSP.Primitives.DependentTableValues

/-! Initialize the contraction sweep's actual representative/member rows once.
Subsequent bands reuse and update these arrays. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def buildStoredSampleSweepInit (t : ℕ) : Comp {state : SmallLargeUF t //state=slInit t} := by
  let rows := buildDependentTable (fun vertex : Fin t =>
    Comp.emitN .arrayWrite 2 (vertex,[vertex]))
  let count := Comp.emit .arrayRead t
  let state : SmallLargeUF t := ⟨(fun vertex =>(rows.val vertex).1),(fun vertex =>(rows.val vertex).2),count.val⟩
  have values : rows.val=fun vertex =>(vertex,[vertex]) := by
    funext vertex
    exact buildDependentTable_val _ vertex
  have correct : state=slInit t := by
    change (⟨(fun vertex =>(rows.val vertex).1),(fun vertex =>(rows.val vertex).2),t⟩ : SmallLargeUF t)=_
    rw [values]
    rfl
  exact ⟨⟨state,correct⟩,rows.trace++count.trace⟩

 theorem buildStoredSampleSweepInit_cost (t : ℕ) : (buildStoredSampleSweepInit t).cost=4*t+1 := by
  have hr := buildDependentTable_cost (fun vertex : Fin t =>Comp.emitN .arrayWrite 2 (vertex,[vertex]))
  simp only [Comp.emitN_cost,List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul] at hr
  unfold buildStoredSampleSweepInit
  simp only [Comp.cost,List.length_append]
  change (buildDependentTable (fun vertex : Fin t =>Comp.emitN .arrayWrite 2 (vertex,[vertex]))).cost+1=_
  omega
noncomputable def buildStoredSampleEmptyCache {n : ℕ} (β : Fin n→Type) : Comp ((i : Fin n)→Option (β i)) :=
  buildDependentTable (fun i =>Comp.emit .arrayWrite (none : Option (β i)))

 theorem buildStoredSampleEmptyCache_val {n : ℕ} (β : Fin n→Type) (i : Fin n) :
    (buildStoredSampleEmptyCache β).val i=none := buildDependentTable_val _ i

 theorem buildStoredSampleEmptyCache_cost {n : ℕ} (β : Fin n→Type) :
    (buildStoredSampleEmptyCache β).cost=3*n := by
  rw [buildStoredSampleEmptyCache,buildDependentTable_cost]
  simp only [Comp.emit_cost,List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul]
  omega

end SSSP.Routing
