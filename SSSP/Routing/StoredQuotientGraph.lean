import SSSP.Routing.BandQuotients
import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.EulerTourConstruction
import SSSP.Primitives.GraphDataEquality

/-! Store quotient edge rows once, then scatter each edge into its endpoint
incidence lists. The output has the same ordered graph data as the reference. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical
private theorem quotientIncidenceTotal {n m : ℕ} (source target : Fin m → Fin n) :
    (∑v : Fin n, ((List.finRange m).filter (fun e => decide (source e=v ∨ target e=v))).length) ≤ 2*m := by
  have h : ∀ edges : List (Fin m),
      (∑v : Fin n, (edges.filter (fun e => decide (source e=v ∨ target e=v))).length) ≤ 2*edges.length := by
    intro edges
    induction edges with
    | nil => simp
    | cons e es ih =>
      have he : ∀v : Fin n,
          ((e::es).filter (fun j => decide (source j=v ∨ target j=v))).length =
          (if source e=v ∨ target e=v then 1 else 0) +
          (es.filter (fun j => decide (source j=v ∨ target j=v))).length := by
        intro v
        by_cases hv : source e=v ∨ target e=v <;> simp [hv,Nat.add_comm]
      simp only [he,Finset.sum_add_distrib,List.length_cons]
      have hh : (∑v : Fin n, if source e=v ∨ target e=v then 1 else 0) ≤ 2 := by
        calc _ ≤ ∑v : Fin n, ((if source e=v then 1 else 0)+(if target e=v then 1 else 0)) := by
                apply Finset.sum_le_sum
                intro v _
                split_ifs <;> omega
             _ = 2 := by rw [Finset.sum_add_distrib];simp
      omega
  simpa only [List.length_finRange] using h (List.finRange m)


private theorem quotientRow_at {v : ℕ} (rows : Array (Fin v×Fin v×ℝ))
 (es : List (Fin v×Fin v×ℝ)) (he : rows.toList=es) (i : Fin rows.size) :
 rows[i.val]=es[i.val]'(by rw [←he];simpa only [Array.length_toList] using i.isLt) := by
 have h := congrArg (fun xs : List (Fin v×Fin v×ℝ)=>xs[i.val]?) he
 rw [List.getElem?_eq_getElem (by simpa only [Array.length_toList] using i.isLt),
  List.getElem?_eq_getElem (by rw [←he];simpa only [Array.length_toList] using i.isLt)] at h
 simpa only [Array.getElem_toList] using Option.some.inj h

noncomputable def buildStoredQuotientGraph (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) : Comp Multigraph := by
 let rows:=copyWordListToArray es #[]
 have hr : rows.val.toList=es := by simpa using copyWordListToArray_val es #[]
 let src : Fin rows.val.size→Fin v :=fun i=>rows.val[i.val].1
 let dst : Fin rows.val.size→Fin v :=fun i=>rows.val[i.val].2.1
 let incidence:=buildIncidences src dst (List.finRange rows.val.size)
 exact { val:={
   n:=v
   m:=rows.val.size
   u:=src
   v:=dst
   w:=fun i=>rows.val[i.val].2.2
   w_nonneg:=by
    intro i
    rw [quotientRow_at rows.val es hr i]
    exact hnn _ (List.getElem_mem _)
   adj:=incidence.val
   adj_mem:=by intro x i;rw [buildIncidences_val];simp
   adj_nodup:=by intro x;rw [buildIncidences_val];exact (List.nodup_finRange _).filter _
   adj_sum_len:=by
    change (∑x : Fin v,((buildIncidences src dst (List.finRange rows.val.size)).val x).length)≤_
    simp_rw [buildIncidences_val]
    exact quotientIncidenceTotal src dst }
         trace:=rows.trace++incidence.trace }

theorem buildStoredQuotientGraph_val (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) :
 (buildStoredQuotientGraph v es hnn).val=(buildMultigraphFromEdges v es hnn).val := by
 let rows:=copyWordListToArray es #[]
 have hr : rows.val.toList=es := by simpa using copyWordListToArray_val es #[]
 have hm : rows.val.size=es.length := by simpa only [Array.length_toList] using congrArg List.length hr
 have hu := Multigraph.finFunction_heq rfl hm
  (buildStoredQuotientGraph v es hnn).val.u (buildMultigraphFromEdges v es hnn).val.u (by
   intro i
   change rows.val[i.val].1=(es[i.val]'(by simpa only [hm] using i.isLt)).1
   rw [quotientRow_at rows.val es hr i])
 have hv := Multigraph.finFunction_heq rfl hm
  (buildStoredQuotientGraph v es hnn).val.v (buildMultigraphFromEdges v es hnn).val.v (by
   intro i
   change rows.val[i.val].2.1=(es[i.val]'(by simpa only [hm] using i.isLt)).2.1
   rw [quotientRow_at rows.val es hr i])
 have hw := Multigraph.finRealFunction_heq hm
  (buildStoredQuotientGraph v es hnn).val.w (buildMultigraphFromEdges v es hnn).val.w (by
   intro i
   change rows.val[i.val].2.2=(es[i.val]'(by simpa only [hm] using i.isLt)).2.2
   rw [quotientRow_at rows.val es hr i])
 apply Multigraph.eq_of_ordered_arrays
  (A:=(buildStoredQuotientGraph v es hnn).val)
  (B:=(buildMultigraphFromEdges v es hnn).val) rfl hm hu hv hw
 · funext x
   exact buildIncidences_val _ _ _ x
 · rfl

theorem buildStoredQuotientGraph_n (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) : (buildStoredQuotientGraph v es hnn).val.n=v := rfl

theorem buildStoredQuotientGraph_m (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) : (buildStoredQuotientGraph v es hnn).val.m=es.length := by
 change (copyWordListToArray es #[]).val.size=es.length
 have h:=congrArg List.length (copyWordListToArray_val es #[])
 simpa only [Array.length_toList,Array.toList_empty,List.nil_append] using h

theorem buildStoredQuotientGraph_u (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) (e : Fin (buildStoredQuotientGraph v es hnn).val.m) :
 (buildStoredQuotientGraph v es hnn).val.u e=
 (es[e.val]'(by rw [←buildStoredQuotientGraph_m v es hnn];exact e.isLt)).1 := by
 let rows:=copyWordListToArray es #[]
 have hr : rows.val.toList=es := by simpa using copyWordListToArray_val es #[]
 change rows.val[e.val].1=_
 rw [quotientRow_at rows.val es hr e]

theorem buildStoredQuotientGraph_v (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) (e : Fin (buildStoredQuotientGraph v es hnn).val.m) :
 (buildStoredQuotientGraph v es hnn).val.v e=
 (es[e.val]'(by rw [←buildStoredQuotientGraph_m v es hnn];exact e.isLt)).2.1 := by
 let rows:=copyWordListToArray es #[]
 have hr : rows.val.toList=es := by simpa using copyWordListToArray_val es #[]
 change rows.val[e.val].2.1=_
 rw [quotientRow_at rows.val es hr e]

theorem buildStoredQuotientGraph_w (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) (e : Fin (buildStoredQuotientGraph v es hnn).val.m) :
 (buildStoredQuotientGraph v es hnn).val.w e=
 (es[e.val]'(by rw [←buildStoredQuotientGraph_m v es hnn];exact e.isLt)).2.2 := by
 let rows:=copyWordListToArray es #[]
 have hr : rows.val.toList=es := by simpa using copyWordListToArray_val es #[]
 change rows.val[e.val].2.2=_
 rw [quotientRow_at rows.val es hr e]

theorem buildStoredQuotientGraph_cost (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) : (buildStoredQuotientGraph v es hnn).cost≤v+9*es.length := by
 let rows:=copyWordListToArray es #[]
 have hr : rows.val.toList=es := by simpa using copyWordListToArray_val es #[]
 have hm : rows.val.size=es.length := by simpa only [Array.length_toList] using congrArg List.length hr
 have hc:=buildIncidences_cost (fun i : Fin rows.val.size=>rows.val[i.val].1)
  (fun i : Fin rows.val.size=>rows.val[i.val].2.1) (List.finRange rows.val.size)
 have hs:=copyWordListToArray_cost es #[]
 simp only [List.length_finRange,hm] at hc
 change rows.cost=2*es.length at hs
 unfold buildStoredQuotientGraph
 simp only [Comp.cost,List.length_append]
 change rows.cost+(buildIncidences (fun i : Fin rows.val.size=>rows.val[i.val].1)
  (fun i : Fin rows.val.size=>rows.val[i.val].2.1) (List.finRange rows.val.size)).cost≤_
 omega

theorem buildStoredQuotientGraph_cost_reference (v : ℕ) (es : List (Fin v×Fin v×ℝ))
 (hnn : ∀e∈es,0≤e.2.2) :
 (buildStoredQuotientGraph v es hnn).cost≤4*(buildMultigraphFromEdges v es hnn).cost := by
 have hc:=buildStoredQuotientGraph_cost v es hnn
 have hr : (buildMultigraphFromEdges v es hnn).cost=2*v+4*es.length := by
  simp only [buildMultigraphFromEdges,Comp.emitN_cost]
 rw [hr]
 omega
end SSSP.Routing
