import SSSP.Primitives.ComponentFloodCore

/-! Shared-array invariants and telescoping cost of one adjacency scan. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem flood_mark_sound {H : Digraph} (R : FloodRelation H) (labels : FloodLabels H.k)
    (v root : Fin H.k) (hs : FloodSound R labels) (hrel : R.related root v) :
    FloodSound R (Function.update labels v (some root)) := by
  intro u c hu
  by_cases he : u=v
  · subst u
    simp only [Function.update_self,Option.some.injEq] at hu
    subst c
    exact R.symm hrel
  · exact hs u c ((Function.update_of_ne he _ _).symm.trans hu)

 theorem flood_mark_compatible {H : Digraph} (R : FloodRelation H) (labels : FloodLabels H.k)
    (v root : Fin H.k) (hc : FloodCompatible R root labels) :
    FloodCompatible R root (Function.update labels v (some root)) := by
  intro u c hu hrel
  by_cases he : u=v
  · subst u
    exact (Option.some.inj ((Function.update_self v (some root) labels).symm.trans hu)).symm
  · exact hc u c ((Function.update_of_ne he _ _).symm.trans hu) hrel

structure FloodRunSpec (H : Digraph) (R : FloodRelation H) (root v : Fin H.k)
    (before : FloodLabels H.k) (run : Comp (FloodLabels H.k)) : Prop where
  grows : FloodExtends before run.val
  sound : FloodSound R run.val
  compatible : FloodCompatible R root run.val
  visited : run.val v=some root
  newlyClosed : FloodNewClosed H before run.val
  cost : run.cost+floodPotential H run.val≤floodPotential H before+2

structure FloodScanSpec (H : Digraph) (R : FloodRelation H) (root : Fin H.k)
    (before : FloodLabels H.k) (vertices : List (Fin H.k)) (run : Comp (FloodLabels H.k)) : Prop where
  grows : FloodExtends before run.val
  sound : FloodSound R run.val
  compatible : FloodCompatible R root run.val
  visited : ∀v∈vertices,run.val v=some root
  newlyClosed : FloodNewClosed H before run.val
  cost : run.cost+floodPotential H run.val≤floodPotential H before+3*vertices.length

 theorem scanFloodChildren_spec (H : Digraph) (R : FloodRelation H) (root : Fin H.k) (fuel : ℕ)
    (visit : Fin H.k → FloodLabels H.k → Comp (FloodLabels H.k))
    (hvisit : ∀v labels,FloodSound R labels → FloodCompatible R root labels → floodMissing labels≤fuel →
      R.related root v → FloodRunSpec H R root v labels (visit v labels))
    (vertices : List (Fin H.k)) (labels : FloodLabels H.k)
    (hs : FloodSound R labels) (hc : FloodCompatible R root labels) (hb : floodMissing labels≤fuel)
    (hrel : ∀v∈vertices,R.related root v) :
    FloodScanSpec H R root labels vertices (scanFloodChildren visit vertices labels) := by
  induction vertices generalizing labels with
  | nil=>
    refine ⟨FloodExtends.refl labels,hs,hc,?_,?_,?_⟩
    · intro v hv;cases hv
    · intro u c hu hsome
      change labels u=some c at hsome
      rw [hu] at hsome
      cases hsome
    · simp [scanFloodChildren,Comp.cost,Comp.pure]
  | cons v rest ih=>
    let first:=visit v labels
    have hfirst:=hvisit v labels hs hc hb (hrel v List.mem_cons_self)
    have hmissing : floodMissing first.val≤fuel :=
      (floodWeightSum_mono (fun _=>1) hfirst.grows).trans hb
    have hrest:=ih first.val hfirst.sound hfirst.compatible hmissing
      (fun w hw=>hrel w (List.mem_cons_of_mem v hw))
    refine { grows:=hfirst.grows.trans hrest.grows
             sound:=hrest.sound
             compatible:=hrest.compatible
             visited:=?_
             newlyClosed:=hfirst.newlyClosed.trans hrest.newlyClosed hrest.grows
             cost:=?_ }
    · intro w hw
      rcases List.mem_cons.mp hw with he|hw
      · subst w
        exact hrest.grows v root hfirst.visited
      · exact hrest.visited w hw
    · have hfcost:=hfirst.cost
      have hrcost:=hrest.cost
      change first.cost+floodPotential H first.val≤floodPotential H labels+2 at hfcost
      simp only [scanFloodChildren,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
      change 1+(first.cost+(scanFloodChildren visit rest first.val).cost)+
        floodPotential H (scanFloodChildren visit rest first.val).val≤floodPotential H labels+3*(rest.length+1)
      omega
end SSSP.Primitives
