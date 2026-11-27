import SSSP.Primitives.ComponentFloodScan

/-! The shared flood closes every newly visited vertex. Its cost telescopes
against one vertex-plus-adjacency potential; no component repeats a graph scan. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 theorem componentFlood_spec (H : Digraph) (R : FloodRelation H) (root : Fin H.k) :
    ∀fuel v labels,FloodSound R labels → FloodCompatible R root labels → floodMissing labels≤fuel →
      R.related root v → FloodRunSpec H R root v labels (componentFlood H root fuel v labels) := by
  intro fuel
  induction fuel with
  | zero=>
    intro v labels hs hc hb hrel
    obtain ⟨c,hcval⟩ := floodMissing_zero labels (by omega) v
    have he : c=root := hc v c hcval hrel
    subst c
    simp only [componentFlood,Comp.pure]
    refine ⟨FloodExtends.refl labels,hs,hc,hcval,?_,?_⟩
    · intro u c hu hsome
      change labels u=some c at hsome
      rw [hu] at hsome
      cases hsome
    · simp only [Comp.cost,List.length_nil]
      omega
  | succ fuel ih=>
    intro v labels hs hc hb hrel
    cases hv : labels v with
    | some c=>
      have he : c=root := hc v c hv hrel
      subst c
      simp only [componentFlood,Comp.bind,Comp.emit,hv,Comp.pure]
      refine ⟨FloodExtends.refl labels,hs,hc,hv,?_,?_⟩
      · intro u c hu hsome
        change labels u=some c at hsome
        rw [hu] at hsome
        cases hsome
      · simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
        omega
    | none=>
      let marked:=Function.update labels v (some root)
      have hgrow : FloodExtends labels marked := flood_mark_extends labels v root hv
      have hsmarked : FloodSound R marked := flood_mark_sound R labels v root hs hrel
      have hcmarked : FloodCompatible R root marked := flood_mark_compatible R labels v root hc
      have hmissing : floodMissing marked≤fuel := by
        have hdrop:=floodMissing_mark labels v root hv
        change floodMissing marked+1=floodMissing labels at hdrop
        omega
      have hneighbors : ∀w∈H.adj v,R.related root w := fun w hw=>R.trans hrel (R.arc v w hw)
      have hscan := scanFloodChildren_spec H R root fuel (componentFlood H root fuel) ih (H.adj v) marked
        hsmarked hcmarked hmissing hneighbors
      simp only [componentFlood,Comp.bind,Comp.emit,hv]
      refine { grows:=hgrow.trans hscan.grows
               sound:=hscan.sound
               compatible:=hscan.compatible
               visited:=hscan.grows v root (Function.update_self v (some root) labels)
               newlyClosed:=?_
               cost:=?_ }
      · intro u c hu hsome w hw
        by_cases he : u=v
        · subst u
          have hvroot:=hscan.grows v root (Function.update_self v (some root) labels)
          have heq : root=c := Option.some.inj (hvroot.symm.trans hsome)
          subst c
          exact hscan.visited w hw
        · exact hscan.newlyClosed u c ((Function.update_of_ne he _ _).trans hu) hsome w hw
      · have hcost:=hscan.cost
        have hdrop:=floodWeightSum_mark (fun u=>5+3*(H.adj u).length) labels v root hv
        change floodPotential H marked+(5+3*(H.adj v).length)=floodPotential H labels at hdrop
        simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
        simp only [Comp.cost] at hcost
        change 1+(1+(1+(1+1+(scanFloodChildren (componentFlood H root fuel) (H.adj v) marked).trace.length)))+
          floodPotential H (scanFloodChildren (componentFlood H root fuel) (H.adj v) marked).val≤floodPotential H labels+2
        omega
end SSSP.Primitives
