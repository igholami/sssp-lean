import SSSP.Primitives.ComponentFloodForest

/-! Materialize total component-root IDs from the shared traversal's filled
optional label array. No representative is selected semantically. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 def readFloodRoot {n : ℕ} (labels : FloodLabels n) (v : Fin n) : Comp (Fin n) :=
  Comp.bind (Comp.emit .arrayRead (labels v)) fun entry=>
  Comp.bind (Comp.emit .branch entry) fun entry=>match entry with
    | none=>Comp.pure v
    | some c=>Comp.pure c

@[simp] theorem readFloodRoot_val {n : ℕ} (labels : FloodLabels n) (v : Fin n) :
    (readFloodRoot labels v).val=(labels v).getD v := by
  cases hv : labels v <;> simp [readFloodRoot,Comp.bind_val',Comp.emit_val,Comp.pure_val,hv]

 theorem readFloodRoot_cost {n : ℕ} (labels : FloodLabels n) (v : Fin n) : (readFloodRoot labels v).cost=2 := by
  cases hv : labels v <;> simp [readFloodRoot,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost,hv]

 def copyFloodRoots {n : ℕ} (labels : FloodLabels n) : List (Fin n) → (Fin n → Fin n) → Comp (Fin n → Fin n)
  | [],out=>Comp.pure out
  | v::rest,out=>Comp.bind (readFloodRoot labels v) fun c=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out v c)) fun next=>copyFloodRoots labels rest next

 theorem copyFloodRoots_val {n : ℕ} (labels : FloodLabels n) (vs : List (Fin n)) (out : Fin n → Fin n) (v : Fin n) :
    (copyFloodRoots labels vs out).val v=if v∈vs then (labels v).getD v else out v := by
  induction vs generalizing out with
  | nil=>rfl
  | cons u rest ih=>
    simp only [copyFloodRoots,Comp.bind_val',Comp.emit_val,readFloodRoot_val,ih]
    by_cases hm : v∈rest
    · simp [hm]
    · by_cases he : v=u
      · subst u;simp [hm]
      · simp [hm,he,Function.update_of_ne he]

 theorem copyFloodRoots_cost {n : ℕ} (labels : FloodLabels n) (vs : List (Fin n)) (out : Fin n → Fin n) :
    (copyFloodRoots labels vs out).cost=3*vs.length := by
  induction vs generalizing out with
  | nil=>rfl
  | cons v rest ih=>simp [copyFloodRoots,Comp.bind_cost',readFloodRoot_cost,Comp.emit_cost,Comp.emit_val,ih];omega

structure RootedFloodComponents (H : Digraph) (R : FloodRelation H) where
  root : Fin H.k → Fin H.k
  related : ∀v,R.related v (root v)
  same_iff : ∀u v,root u=root v ↔ R.related u v

namespace FilledFloodComponents
variable {H : Digraph} {R : FloodRelation H} (filled : FilledFloodComponents H R)

 def buildRoots : Comp (RootedFloodComponents H R) := by
  let initial:=Comp.emitN .arrayWrite H.k (id : Fin H.k → Fin H.k)
  let run:=copyFloodRoots filled.labels (List.finRange H.k) initial.val
  have hlabel : ∀v,filled.labels v=some (run.val v) := by
    intro v
    rw [copyFloodRoots_val]
    simp only [List.mem_finRange,ite_true]
    obtain ⟨c,hc⟩ := filled.present v
    rw [hc]
    rfl
  exact {
    val:={
      root:=run.val
      related:=fun v=>filled.sound v _ (hlabel v)
      same_iff:=by
        intro u v
        constructor
        · intro he
          have hv:=filled.sound v _ (hlabel v)
          rw [←he] at hv
          exact R.trans (filled.sound u _ (hlabel u)) (R.symm hv)
        · intro hrel
          exact Option.some.inj ((R.closed filled.labels filled.closed u v _ (hlabel u) hrel).symm.trans (hlabel v)) }
    trace:=initial.trace++run.trace }

 theorem buildRoots_cost : filled.buildRoots.cost=4*H.k := by
  simp only [buildRoots,Comp.cost,List.length_append]
  change (Comp.emitN .arrayWrite H.k id).cost+(copyFloodRoots filled.labels (List.finRange H.k) _).cost=_
  rw [Comp.emitN_cost,copyFloodRoots_cost,List.length_finRange]
  omega
end FilledFloodComponents

 def buildRootedFloodComponents (H : Digraph) (R : FloodRelation H) : Comp (RootedFloodComponents H R) :=
  Comp.bind (buildFilledFloodComponents H R) FilledFloodComponents.buildRoots

 theorem buildRootedFloodComponents_cost (H : Digraph) (R : FloodRelation H) :
    (buildRootedFloodComponents H R).cost≤14*H.k+3*H.l := by
  have h:=buildFilledFloodComponents_cost H R
  rw [buildRootedFloodComponents,Comp.bind_cost',FilledFloodComponents.buildRoots_cost]
  omega
end SSSP.Primitives
