import SSSP.Primitives.ComponentFloodCorrectness

/-! One shared forest traversal, with one label-array initialization and a
single outer vertex scan. Completed components are never traversed again. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem floodMissing_le {n : ℕ} (labels : FloodLabels n) : floodMissing labels≤n := by
  calc
    floodMissing labels≤∑_v : Fin n,1 := by
      change (∑v : Fin n,if labels v=none then (1:ℕ) else 0)≤∑_v : Fin n,1
      apply Finset.sum_le_sum
      intro v hv
      split_ifs <;> omega
    _ = n := by simp

 def componentForest (H : Digraph) : List (Fin H.k) → FloodLabels H.k → Comp (FloodLabels H.k)
  | [],labels=>Comp.pure labels
  | root::rest,labels=>
    Comp.bind (Comp.emit .arrayRead (labels root)) fun old=>
    Comp.bind (Comp.emit .branch old) fun old=>match old with
    | some _=>componentForest H rest labels
    | none=>Comp.bind (componentFlood H root H.k root labels) (componentForest H rest)

structure FloodForestSpec (H : Digraph) (R : FloodRelation H) (vertices : List (Fin H.k))
    (before : FloodLabels H.k) (run : Comp (FloodLabels H.k)) : Prop where
  grows : FloodExtends before run.val
  sound : FloodSound R run.val
  closed : FloodClosed H run.val
  visited : ∀v∈vertices,∃c,run.val v=some c
  cost : run.cost+floodPotential H run.val≤floodPotential H before+4*vertices.length

 theorem componentForest_spec (H : Digraph) (R : FloodRelation H) (vertices : List (Fin H.k))
    (labels : FloodLabels H.k) (hs : FloodSound R labels) (hclosed : FloodClosed H labels) :
    FloodForestSpec H R vertices labels (componentForest H vertices labels) := by
  induction vertices generalizing labels with
  | nil=>
    refine ⟨FloodExtends.refl labels,hs,hclosed,?_,?_⟩
    · intro v hv;cases hv
    · simp [componentForest,Comp.cost,Comp.pure]
  | cons root rest ih=>
    cases hv : labels root with
    | some c=>
      have ht:=ih labels hs hclosed
      simp only [componentForest,Comp.bind,Comp.emit,hv]
      refine {grows:=ht.grows,sound:=ht.sound,closed:=ht.closed,visited:=?_,cost:=?_}
      · intro v hmem
        rcases List.mem_cons.mp hmem with he|hmem
        · subst v;exact ⟨c,ht.grows root c hv⟩
        · exact ht.visited v hmem
      · have hc:=ht.cost
        simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
        simp only [Comp.cost] at hc
        omega
    | none=>
      have hcompatible : FloodCompatible R root labels := by
        intro u c hu hrel
        have hr:=R.closed labels hclosed u root c hu (R.symm hrel)
        rw [hv] at hr
        cases hr
      let first:=componentFlood H root H.k root labels
      have hfirst:=componentFlood_spec H R root H.k root labels hs hcompatible (floodMissing_le labels) (R.refl root)
      have hfirstClosed:=hclosed.extend hfirst.newlyClosed hfirst.grows
      have ht:=ih first.val hfirst.sound hfirstClosed
      simp only [componentForest,Comp.bind,Comp.emit,hv]
      refine {grows:=hfirst.grows.trans ht.grows,sound:=ht.sound,closed:=ht.closed,visited:=?_,cost:=?_}
      · intro v hmem
        rcases List.mem_cons.mp hmem with he|hmem
        · subst v;exact ⟨root,ht.grows root root hfirst.visited⟩
        · exact ht.visited v hmem
      · have hc:=ht.cost
        have hf:=hfirst.cost
        change first.cost+floodPotential H first.val≤floodPotential H labels+2 at hf
        simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
        simp only [Comp.cost] at hc hf
        dsimp only [first] at hc hf
        omega

structure FilledFloodComponents (H : Digraph) (R : FloodRelation H) where
  labels : FloodLabels H.k
  present : ∀v,∃c,labels v=some c
  sound : FloodSound R labels
  closed : FloodClosed H labels

 def buildFilledFloodComponents (H : Digraph) (R : FloodRelation H) : Comp (FilledFloodComponents H R) := by
  let initial:=Comp.emitN .arrayWrite H.k (fun _ : Fin H.k=>(none : Option (Fin H.k)))
  let run:=componentForest H (List.finRange H.k) initial.val
  have hs : FloodSound R initial.val := by intro u c hu;cases hu
  have hc : FloodClosed H initial.val := by intro u c hu;cases hu
  have h:=componentForest_spec H R (List.finRange H.k) initial.val hs hc
  exact ⟨⟨run.val,fun v=>h.visited v (List.mem_finRange v),h.sound,h.closed⟩,initial.trace++run.trace⟩

 theorem buildFilledFloodComponents_cost (H : Digraph) (R : FloodRelation H) :
    (buildFilledFloodComponents H R).cost≤10*H.k+3*H.l := by
  let initial : FloodLabels H.k:=fun _=>none
  have hs : FloodSound R initial := by intro u c hu;cases hu
  have hc : FloodClosed H initial := by intro u c hu;cases hu
  have h:=componentForest_spec H R (List.finRange H.k) initial hs hc
  have hpotential : floodPotential H initial≤5*H.k+3*H.l := by
    unfold floodPotential floodWeightSum
    simp only [initial,ite_true,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [←Finset.mul_sum]
    simp only [nsmul_eq_mul,Nat.cast_id]
    have hadj:=H.adj_sum_len
    omega
  have hcost:=h.cost
  simp only [List.length_finRange] at hcost
  simp only [buildFilledFloodComponents,Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change H.k+(componentForest H (List.finRange H.k) initial).trace.length≤_
  simp only [Comp.cost] at hcost
  omega
end SSSP.Primitives
