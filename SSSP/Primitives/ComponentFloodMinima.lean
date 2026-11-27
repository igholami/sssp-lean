import SSSP.Primitives.ComponentFloodLabels
import SSSP.Primitives.ComponentDepthMinimum
import SSSP.Primitives.ComponentLabels

/-! One word-min reduction per actual traversal label, followed by representative
copying. Minimum vertex IDs are computed, never obtained from semantic choice. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 def readFloodMinimum {n : ℕ} (key : Fin n → Fin n) (cache : Fin n → Option (Fin n)) (v : Fin n) : Comp (Fin n) :=
  Comp.bind (Comp.emit .arrayRead (key v)) fun c=>
  Comp.bind (Comp.emit .arrayRead (cache c)) fun entry=>
  Comp.bind (Comp.emit .branch entry) fun entry=>match entry with
    | none=>Comp.pure v
    | some selected=>Comp.pure selected

@[simp] theorem readFloodMinimum_val {n : ℕ} (key : Fin n → Fin n) (cache : Fin n → Option (Fin n)) (v : Fin n) :
    (readFloodMinimum key cache v).val=(cache (key v)).getD v := by
  cases h : cache (key v) <;> simp [readFloodMinimum,h,Comp.bind_val',Comp.emit_val,Comp.pure_val]

 theorem readFloodMinimum_cost {n : ℕ} (key : Fin n → Fin n) (cache : Fin n → Option (Fin n)) (v : Fin n) :
    (readFloodMinimum key cache v).cost=3 := by
  cases h : cache (key v) <;> simp [readFloodMinimum,h,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

 def copyFloodMinima {n : ℕ} (key : Fin n → Fin n) (cache : Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → Fin n) → Comp (Fin n → Fin n)
  | [],out=>Comp.pure out
  | v::rest,out=>Comp.bind (readFloodMinimum key cache v) fun selected=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out v selected)) fun next=>copyFloodMinima key cache rest next

 theorem copyFloodMinima_val {n : ℕ} (key : Fin n → Fin n) (cache : Fin n → Option (Fin n))
    (vs : List (Fin n)) (out : Fin n → Fin n) (v : Fin n) :
    (copyFloodMinima key cache vs out).val v=if v∈vs then (cache (key v)).getD v else out v := by
  induction vs generalizing out with
  | nil=>rfl
  | cons u rest ih=>
    simp only [copyFloodMinima,Comp.bind_val',Comp.emit_val,readFloodMinimum_val,ih]
    by_cases hm : v∈rest
    · simp [hm]
    · by_cases he : v=u
      · subst u;simp [hm]
      · simp [hm,he,Function.update_of_ne he]

 theorem copyFloodMinima_cost {n : ℕ} (key : Fin n → Fin n) (cache : Fin n → Option (Fin n))
    (vs : List (Fin n)) (out : Fin n → Fin n) : (copyFloodMinima key cache vs out).cost=4*vs.length := by
  induction vs generalizing out with
  | nil=>rfl
  | cons v rest ih=>simp [copyFloodMinima,Comp.bind_cost',readFloodMinimum_cost,Comp.emit_cost,Comp.emit_val,ih];omega

structure LeastFloodComponents (H : Digraph) (R : FloodRelation H) where
  representative : Fin H.k → Fin H.k
  related : ∀v,R.related v (representative v)
  least : ∀v w,R.related v w → representative v≤w
  same_iff : ∀u v,representative u=representative v ↔ R.related u v
  representatives : List (Fin H.k)
  nodup : representatives.Nodup
  member_iff : ∀v,v∈representatives ↔ representative v=v
  representative_mem : ∀v,representative v∈representatives

namespace RootedFloodComponents
variable {H : Digraph} {R : FloodRelation H} (roots : RootedFloodComponents H R)

 noncomputable def buildLeast : Comp (LeastFloodComponents H R) := by
  let minima:=buildDepthMinima roots.root (fun v=>v.val) (List.finRange H.k)
  let initial:=Comp.emitN .arrayWrite H.k (id : Fin H.k → Fin H.k)
  let copy:=copyFloodMinima roots.root minima.val (List.finRange H.k) initial.val
  have hcache : ∀v,minima.val (roots.root v)=some (copy.val v) := by
    intro v
    rw [copyFloodMinima_val]
    simp only [List.mem_finRange,ite_true]
    have hnonempty : ((List.finRange H.k).filter (fun w=>decide (roots.root w=roots.root v)))≠[] := by
      intro he
      have hm : v∈((List.finRange H.k).filter (fun w=>decide (roots.root w=roots.root v))) := by simp
      rw [he] at hm
      cases hm
    have hnotnone : minima.val (roots.root v)≠none := by
      rw [buildDepthMinima_val]
      exact fun hz=>hnonempty ((minimumDepth_none _ _).mp hz)
    cases h : minima.val (roots.root v) with
    | none=>exact False.elim (hnotnone h)
    | some c=>rfl
  have hminspec : ∀v,copy.val v∈(List.finRange H.k).filter (fun w=>decide (roots.root w=roots.root v)) ∧
      ∀w∈(List.finRange H.k).filter (fun w=>decide (roots.root w=roots.root v)),(copy.val v).val≤w.val := by
    intro v
    exact minimumDepth_spec (fun w : Fin H.k=>w.val) _ _
      ((buildDepthMinima_val roots.root (fun w=>w.val) _ _).symm.trans (hcache v))
  have hkey : ∀v,roots.root (copy.val v)=roots.root v := fun v=>of_decide_eq_true (List.mem_filter.mp (hminspec v).1).2
  have hrelated : ∀v,R.related v (copy.val v) := fun v=>(roots.same_iff v _).mp (hkey v).symm
  have hleast : ∀v w,R.related v w → copy.val v≤w := by
    intro v w hvw
    have hroot := (roots.same_iff v w).mpr hvw
    exact (hminspec v).2 w (by simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq];exact hroot.symm)
  have hsame : ∀u v,copy.val u=copy.val v ↔ R.related u v := by
    intro u v
    constructor
    · intro he
      have hv:=hrelated v
      rw [←he] at hv
      exact R.trans (hrelated u) (R.symm hv)
    · intro hrel
      have hroot:roots.root u=roots.root v := (roots.same_iff u v).mpr hrel
      have hu:=hcache u
      rw [hroot] at hu
      exact Option.some.inj (hu.symm.trans (hcache v))
  let reps:=collectComponentRepresentatives copy.val (List.finRange H.k)
  have hmember : ∀v,v∈reps.val ↔ copy.val v=v := by
    intro v
    rw [collectComponentRepresentatives_val]
    simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have hnd : reps.val.Nodup := by
    rw [collectComponentRepresentatives_val]
    exact (List.nodup_finRange H.k).filter _
  exact {
    val:={
      representative:=copy.val
      related:=hrelated
      least:=hleast
      same_iff:=hsame
      representatives:=reps.val
      nodup:=hnd
      member_iff:=hmember
      representative_mem:=fun v=>(hmember _).mpr ((hsame v _).mpr (hrelated v)).symm }
    trace:=minima.trace++initial.trace++copy.trace++reps.trace }

 theorem buildLeast_cost : roots.buildLeast.cost≤16*H.k := by
  let minima:=buildDepthMinima roots.root (fun v=>v.val) (List.finRange H.k)
  have hm:=buildDepthMinima_cost roots.root (fun v=>v.val) (List.finRange H.k)
  have hc:=copyFloodMinima_cost roots.root minima.val (List.finRange H.k) id
  have hr:=collectComponentRepresentatives_cost (copyFloodMinima roots.root minima.val (List.finRange H.k) id).val (List.finRange H.k)
  simp only [List.length_finRange] at hm hc hr
  simp only [buildLeast,Comp.cost,List.length_append]
  change minima.cost+(Comp.emitN .arrayWrite H.k id).cost+(copyFloodMinima roots.root minima.val (List.finRange H.k) id).cost+
    (collectComponentRepresentatives (copyFloodMinima roots.root minima.val (List.finRange H.k) id).val (List.finRange H.k)).cost≤_
  rw [Comp.emitN_cost]
  change minima.cost≤H.k+7*H.k at hm
  omega
end RootedFloodComponents
end SSSP.Primitives
