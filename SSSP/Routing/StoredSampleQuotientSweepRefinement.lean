import SSSP.Routing.StoredSampleQuotientSweep
import SSSP.Routing.StoredSampleQuotientStepRefinement

/-! Exact paper correspondence and actual all-band operation bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem sweepResult_ext {t : ℕ} {S : SampleGraph t} {anchors : List ℝ} {k : ℕ}
    (left right : StoredSampleReference.SweepRes S anchors k)
    (queries : left.qds=right.qds) (state : left.state=right.state) : left=right := by
  cases left
  cases right
  cases queries
  cases state
  rfl

variable (G : PivotGraph) (ht : 2≤G.t) (S : SampleGraph G.t)
    (sorted : List (SampledEdgeRecord G))
    (sorted_weights : ∀r∈sorted,r.weight=S.w s(r.source,r.target))
    (perm : (sorted.map fun r =>(r.source,r.target)).Perm S.edgeList)
    (sorted_order : (sorted.map fun r =>(r.source,r.target)).Pairwise (fun p q =>S.w s(p.1,p.2)≤S.w s(q.1,q.2)))
    (anchors : List ℝ) (positive : ∀a∈anchors,0<a)
    (spacing : ∀i (hi : i+1<anchors.length),(TParam G.t : ℝ)*anchors[i]≤anchors[i+1])
    (forest : List (SampledEdgeRecord G))
    (forest_weights : ∀r∈forest,r.weight=S.w s(r.source,r.target))
    (forest_order : (forest.map fun r =>(r.source,r.target)).Pairwise (fun p q =>S.w s(p.1,p.2)≤S.w s(q.1,q.2)))
    (light : ∀(W : ℝ)(x y : Fin G.t),SubReachable (S.E.filter fun e =>S.w e<W) x y ↔
      SubReachable (((forest.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).toFinset.filter fun e =>S.w e<W) x y)
include G ht S sorted sorted_weights perm sorted_order anchors positive spacing forest forest_weights forest_order light

private theorem referenceStep_congr (k : ℕ) (hk : k+1≤anchors.length)
    (left right : StoredSampleReference.SweepRes S anchors k) (eq : left=right)
    (hl : StoredSampleReference.SweepInv S (sorted.map fun r =>(r.source,r.target))
      (forest.map fun r =>(r.source,r.target)) anchors k (by omega) left.state)
    (hr : StoredSampleReference.SweepInv S (sorted.map fun r =>(r.source,r.target))
      (forest.map fun r =>(r.source,r.target)) anchors k (by omega) right.state) :
    StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors positive spacing
      (forest.map fun r =>(r.source,r.target)) light k hk left hl=
    StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors positive spacing
      (forest.map fun r =>(r.source,r.target)) light k hk right hr := by
  cases eq
  rfl

 theorem buildStoredQuotientsSweep_val_reference (k : ℕ) (hk : k≤anchors.length) :
    (buildStoredQuotientsSweep G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light k hk).val.val.pairView=
    (StoredSampleReference.buildQuotientsSweep ht S (sorted.map fun r =>(r.source,r.target)) perm sorted_order
      anchors positive spacing (forest.map fun r =>(r.source,r.target)) forest_order light k hk).val.val := by
  induction k with
  | zero =>
    apply sweepResult_ext
    · funext band impossible
      omega
    · simp only [buildStoredQuotientsSweep,StoredSampleReference.buildQuotientsSweep,
        Comp.bind_val',Comp.pure_val,StoredSampleSweepRes.pairView,StoredSampleSweepState.pairView]
      rw [(buildStoredSampleSweepInit G.t).val.property]
  | succ k ih =>
    simp only [buildStoredQuotientsSweep,StoredSampleReference.buildQuotientsSweep,Comp.bind_val']
    rw [buildStoredQuotientsStep_val_reference]
    have eq := referenceStep_congr G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light k hk _ _ (ih (by omega))
      (buildStoredQuotientsSweep G ht S sorted sorted_weights perm sorted_order anchors positive spacing
        forest forest_weights forest_order light k (by omega)).val.property.reference
      (StoredSampleReference.buildQuotientsSweep ht S (sorted.map fun r =>(r.source,r.target)) perm sorted_order
        anchors positive spacing (forest.map fun r =>(r.source,r.target)) forest_order light k (by omega)).val.property
    exact congrArg (fun c =>c.val.val) eq

 theorem buildStoredQuotientsSweep_cost_reference (k : ℕ) (hk : k≤anchors.length) :
    (buildStoredQuotientsSweep G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light k hk).cost≤
    4*(StoredSampleReference.buildQuotientsSweep ht S (sorted.map fun r =>(r.source,r.target)) perm sorted_order
      anchors positive spacing (forest.map fun r =>(r.source,r.target)) forest_order light k hk).cost+
      (4*G.t+1+3*anchors.length) := by
  induction k with
  | zero =>
    simp only [buildStoredQuotientsSweep,StoredSampleReference.buildQuotientsSweep,
      Comp.bind_cost',Comp.pure_cost,buildStoredSampleSweepInit_cost,buildStoredSampleEmptyCache_cost]
    omega
  | succ k ih =>
    let previous :=buildStoredQuotientsSweep G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light k (by omega)
    let paper :=StoredSampleReference.buildQuotientsSweep ht S (sorted.map fun r =>(r.source,r.target)) perm sorted_order
      anchors positive spacing (forest.map fun r =>(r.source,r.target)) forest_order light k (by omega)
    have step :=buildStoredQuotientsStep_cost_reference G ht S sorted perm anchors positive spacing forest light
      k hk previous.val.val previous.val.property
    have eq :=referenceStep_congr G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light k hk previous.val.val.pairView paper.val.val
      (buildStoredQuotientsSweep_val_reference G ht S sorted sorted_weights perm sorted_order anchors positive spacing
        forest forest_weights forest_order light k (by omega)) previous.val.property.reference paper.val.property
    rw [eq] at step
    have prior :=ih (by omega)
    change previous.cost≤4*paper.cost+(4*G.t+1+3*anchors.length) at prior
    simp only [buildStoredQuotientsSweep,StoredSampleReference.buildQuotientsSweep,Comp.bind_cost']
    change previous.cost+_≤4*(paper.cost+_)+_
    dsimp only [previous,paper] at step prior ⊢
    omega

 theorem buildAllStoredQuotients_val_reference :
    (buildAllStoredQuotients G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light).val=
    (StoredSampleReference.buildAllQuotients ht S (sorted.map fun r =>(r.source,r.target)) perm sorted_order
      anchors positive spacing (forest.map fun r =>(r.source,r.target)) forest_order light).val := by
  have eq :=buildStoredQuotientsSweep_val_reference G ht S sorted sorted_weights perm sorted_order anchors positive spacing
    forest forest_weights forest_order light anchors.length (le_refl _)
  exact congrArg (fun out =>fun band =>out.qds band band.isLt) eq

 theorem buildAllStoredQuotients_cost_le (anchors_length : anchors.length≤S.E.card)
    (forest_length : forest.length≤G.t) :
    (buildAllStoredQuotients G ht S sorted sorted_weights perm sorted_order anchors positive spacing
      forest forest_weights forest_order light).cost≤610*(G.t+S.E.card)*uParam G.t := by
  have actual :=buildStoredQuotientsSweep_cost_reference G ht S sorted sorted_weights perm sorted_order anchors positive spacing
    forest forest_weights forest_order light anchors.length (le_refl _)
  have paper :=StoredSampleReference.buildAllQuotients_cost_le ht S (sorted.map fun r =>(r.source,r.target)) perm sorted_order
    anchors anchors_length positive spacing (forest.map fun r =>(r.source,r.target))
    (by simpa only [List.length_map] using forest_length) forest_order light
  have hu :=uParam_ge_two ht
  simp only [buildAllStoredQuotients,StoredSampleReference.buildAllQuotients,Comp.bind_cost',Comp.pure_cost,add_zero] at paper ⊢
  have overhead : 4*G.t+1+3*anchors.length≤10*(G.t+S.E.card)*uParam G.t := by
    have scaled :=Nat.mul_le_mul_left (G.t+S.E.card) hu
    nlinarith
  nlinarith

end SSSP.Routing
