import SSSP.Routing.StoredSampleQuotientStep

/-! The actual band step has the paper step's exact values and a bound on
its own recorded operations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

private theorem quotientAt_congr {t : ℕ} (S : SampleGraph t) (a : ℝ) (ha : 0<a)
    (left right : SmallLargeUF t) (components : left=right)
    (hl : ∀x y,left.comp x=left.comp y ↔SubReachable (S.E.filter fun e =>S.w e<a/(TParam t : ℝ)^2) x y)
    (hr : ∀x y,right.comp x=right.comp y ↔SubReachable (S.E.filter fun e =>S.w e<a/(TParam t : ℝ)^2) x y)
    (xs ys : List (Fin t×Fin t)) (edges : xs=ys)
    (ndx : (xs.map fun p =>s(p.1,p.2)).Nodup) (ndy : (ys.map fun p =>s(p.1,p.2)).Nodup)
    (wx : ∀e : Sym2 (Fin t),(∃p∈xs,s(p.1,p.2)=e) ↔e∈S.E ∧ a/(TParam t : ℝ)^2≤S.w e ∧ S.w e≤(TParam t : ℝ)^2*a)
    (wy : ∀e : Sym2 (Fin t),(∃p∈ys,s(p.1,p.2)=e) ↔e∈S.E ∧ a/(TParam t : ℝ)^2≤S.w e ∧ S.w e≤(TParam t : ℝ)^2*a) :
    buildQuotientAt S a ha left hl xs ndx wx=buildQuotientAt S a ha right hr ys ndy wy := by
  cases components
  cases edges
  rfl

private theorem sweepRes_eq {t : ℕ} {S : SampleGraph t} {anchors : List ℝ} {k : ℕ}
    (left right : StoredSampleReference.SweepRes S anchors k)
    (queries : left.qds=right.qds) (state : left.state=right.state) : left=right := by
  cases left
  cases right
  cases queries
  cases state
  rfl

variable (G : PivotGraph) (ht : 2≤G.t) (S : SampleGraph G.t)
    (sorted : List (SampledEdgeRecord G))
    (perm : (sorted.map fun r =>(r.source,r.target)).Perm S.edgeList)
    (anchors : List ℝ) (positive : ∀a∈anchors,0<a)
    (spacing : ∀i (hi : i+1<anchors.length),(TParam G.t : ℝ)*anchors[i]≤anchors[i+1])
    (forest : List (SampledEdgeRecord G))
    (light : ∀(W : ℝ)(x y : Fin G.t),SubReachable (S.E.filter fun e =>S.w e<W) x y ↔
      SubReachable (((forest.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).toFinset.filter fun e =>S.w e<W) x y)
    (k : ℕ) (hk : k+1≤anchors.length)
    (prev : StoredSampleSweepRes G S anchors k)
    (invariant : StoredSampleSweepInv S sorted forest anchors k (by omega) prev.state)
include G ht S sorted perm anchors positive spacing forest light k hk prev invariant

private theorem window_view :
    let exponent :=2*Nat.clog 2 (4*G.t)
    let lower :=anchors[k]'(by omega)
    let upper :=(Comp.doubleReal exponent lower).val
    ((takeStoredUpTo G upper (dropStoredBelow G exponent lower prev.state.remSorted).val).val.map fun r =>(r.source,r.target))=
      (takeUpTo S.w upper (dropBelow S.w exponent lower (prev.state.remSorted.map fun r =>(r.source,r.target))).val).val := by
  dsimp only
  have dropped_weights : ∀r∈(dropStoredBelow G (2*Nat.clog 2 (4*G.t)) anchors[k] prev.state.remSorted).val,
      r.weight=S.w s(r.source,r.target) := by
    intro r member
    exact invariant.sorted_weights r ((dropStoredBelow_sublist _ _ _ _).subset member)
  have h := takeStoredUpTo_reference G (Comp.doubleReal (2*Nat.clog 2 (4*G.t)) anchors[k]).val S.w
    (dropStoredBelow G (2*Nat.clog 2 (4*G.t)) anchors[k] prev.state.remSorted).val dropped_weights
  rw [dropStoredBelow_reference G _ _ S.w _ invariant.sorted_weights] at h
  exact h

 theorem buildStoredQuotientsStep_state_reference :
    (buildStoredQuotientsStep G ht S sorted perm anchors positive spacing forest light k hk prev invariant).val.val.state.pairView=
      (StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors positive spacing
        (forest.map fun r =>(r.source,r.target)) light k hk prev.pairView invariant.reference).val.val.state := by
  let exponent :=2*Nat.clog 2 (4*G.t)
  let lower :=anchors[k]'(by omega)
  have hc :=contractStoredBelow_reference G exponent lower S.w prev.state.uf prev.state.remForest invariant.forest_weights
  have hd :=dropStoredBelow_reference G exponent lower S.w prev.state.remSorted invariant.sorted_weights
  simp only [buildStoredQuotientsStep,buildStoredTExponent_val,←two_mul,Comp.emit_val]
  change (⟨(contractStoredBelow G exponent lower prev.state.uf prev.state.remForest).val.1,
      ((contractStoredBelow G exponent lower prev.state.uf prev.state.remForest).val.2.map fun r =>(r.source,r.target)),
      ((dropStoredBelow G exponent lower prev.state.remSorted).val.map fun r =>(r.source,r.target))⟩ : StoredSampleReference.SweepState G.t)=
    ⟨(contractBelow S.w exponent lower prev.state.uf (prev.state.remForest.map fun r =>(r.source,r.target))).val.1,
      (contractBelow S.w exponent lower prev.state.uf (prev.state.remForest.map fun r =>(r.source,r.target))).val.2,
      (dropBelow S.w exponent lower (prev.state.remSorted.map fun r =>(r.source,r.target))).val⟩
  have components := congrArg Prod.fst hc
  have remaining := congrArg Prod.snd hc
  dsimp only at components remaining
  rw [components,remaining,hd]

 theorem buildStoredQuotientsStep_val_reference :
    (buildStoredQuotientsStep G ht S sorted perm anchors positive spacing forest light k hk prev invariant).val.val.pairView=
      (StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors positive spacing
        (forest.map fun r =>(r.source,r.target)) light k hk prev.pairView invariant.reference).val.val := by
  have hc :=contractStoredBelow_reference G (2*Nat.clog 2 (4*G.t)) anchors[k] S.w prev.state.uf prev.state.remForest invariant.forest_weights
  have hw :=window_view G ht S sorted perm anchors positive spacing forest light k hk prev invariant
  apply sweepRes_eq
  · funext band bound
    by_cases current : band=(⟨k,Nat.lt_of_succ_le hk⟩ : Fin anchors.length)
    · subst band
      simp only [buildStoredQuotientsStep,buildStoredTExponent_val,←two_mul,StoredSampleSweepRes.pairView,StoredSampleSweepRes.qds,
        StoredSampleReference.buildQuotientsStep,Comp.bind_val',Comp.pure_val,Comp.emit_val,id,
        Function.update_self,Option.get_some,Nat.lt_irrefl,↓reduceDIte]
      rw [buildStoredSampleQuotientAt_val]
      apply congrArg Comp.val
      apply quotientAt_congr
      · exact congrArg Prod.fst hc
      · exact hw
    · have earlier : band.val<k := by
        have ne : band.val≠k := fun eq =>current (Fin.ext eq)
        omega
      simp only [buildStoredQuotientsStep,buildStoredTExponent_val,←two_mul,StoredSampleSweepRes.pairView,StoredSampleSweepRes.qds,
        StoredSampleReference.buildQuotientsStep,Comp.bind_val',Comp.pure_val,Comp.emit_val,id,
        Function.update_of_ne current,earlier,↓reduceDIte] <;> rfl
  · exact buildStoredQuotientsStep_state_reference G ht S sorted perm anchors positive spacing forest light k hk prev invariant

 theorem buildStoredQuotientsStep_cost_reference :
    (buildStoredQuotientsStep G ht S sorted perm anchors positive spacing forest light k hk prev invariant).cost≤
      4*(StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors positive spacing
        (forest.map fun r =>(r.source,r.target)) light k hk prev.pairView invariant.reference).cost := by
  let exponent := 2*Nat.clog 2 (4*G.t)
  let readLower := Comp.emit .arrayRead (anchors[k]'(by omega))
  let lower := readLower.val
  have lower_positive : 0<lower := positive _ (List.getElem_mem (by omega))
  let contracted := contractStoredBelow G exponent lower prev.state.uf prev.state.remForest
  let dropped := dropStoredBelow G exponent lower prev.state.remSorted
  let upper := Comp.doubleReal exponent lower
  let window := takeStoredUpTo G upper.val dropped.val
  have dropped_weights : ∀r∈dropped.val,r.weight=S.w s(r.source,r.target) := by
    intro r member
    exact invariant.sorted_weights r ((dropStoredBelow_sublist G exponent lower prev.state.remSorted).subset member)
  have window_weights : ∀r∈window.val,r.weight=S.w s(r.source,r.target) := by
    intro r member
    exact dropped_weights r ((takeStoredUpTo_sublist G upper.val dropped.val).subset member)
  have contraction_view := contractStoredBelow_reference G exponent lower S.w prev.state.uf prev.state.remForest invariant.forest_weights
  have drop_view := dropStoredBelow_reference G exponent lower S.w prev.state.remSorted invariant.sorted_weights
  have window_view := takeStoredUpTo_reference G upper.val S.w dropped.val dropped_weights
  rw [drop_view] at window_view
  have certificate := StoredSampleReference.quotientWindow_spec ht S (sorted.map fun r =>(r.source,r.target)) perm
    anchors positive spacing (forest.map fun r =>(r.source,r.target)) light k hk prev.pairView invariant.reference
  have connectivity : ∀x y,contracted.val.1.comp x=contracted.val.1.comp y ↔
      SubReachable (S.E.filter fun e =>S.w e<lower/(TParam G.t : ℝ)^2) x y := by
    intro x y
    have components := congrArg Prod.fst contraction_view
    rw [components]
    exact certificate.1 x y
  have window_nodup : ((window.val.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).Nodup := by
    rw [window_view]
    exact certificate.2.1
  have window_members : ∀e : Sym2 (Fin G.t),(∃p∈window.val.map (fun r =>(r.source,r.target)),s(p.1,p.2)=e) ↔
      e∈S.E ∧ lower/(TParam G.t : ℝ)^2≤S.w e ∧ S.w e≤(TParam G.t : ℝ)^2*lower := by
    intro edge
    rw [window_view]
    exact certificate.2.2 edge
  let quotient := buildStoredSampleQuotientAt G S lower lower_positive contracted.val.1 connectivity
    window.val window_weights window_nodup window_members
  let referenceContract := contractBelow S.w exponent lower prev.state.uf (prev.state.remForest.map fun r =>(r.source,r.target))
  let referenceDrop := dropBelow S.w exponent lower (prev.state.remSorted.map fun r =>(r.source,r.target))
  let referenceWindow := takeUpTo S.w upper.val referenceDrop.val
  let referenceQuotient := buildQuotientAt S lower lower_positive referenceContract.val.1 certificate.1
    referenceWindow.val certificate.2.1 certificate.2.2
  have hc := contractStoredBelow_cost G exponent lower S.w prev.state.uf prev.state.remForest invariant.forest_weights
  change contracted.cost≤4*referenceContract.cost at hc
  have hd := dropStoredBelow_cost G exponent lower S.w prev.state.remSorted invariant.sorted_weights
  change dropped.cost≤2*referenceDrop.cost at hd
  have hw := takeStoredUpTo_cost G upper.val S.w dropped.val dropped_weights
  conv at hw => rhs; rw [drop_view]
  change window.cost≤2*referenceWindow.cost at hw
  have hq := buildStoredSampleQuotientAt_cost_reference G S lower lower_positive contracted.val.1 connectivity
    window.val window_weights window_nodup window_members
  change quotient.cost≤4*(buildQuotientAt S lower lower_positive contracted.val.1 connectivity
    (window.val.map fun r =>(r.source,r.target)) window_nodup window_members).cost at hq
  have quotient_eq : buildQuotientAt S lower lower_positive contracted.val.1 connectivity
      (window.val.map fun r =>(r.source,r.target)) window_nodup window_members=referenceQuotient := by
    apply quotientAt_congr
    · exact congrArg Prod.fst contraction_view
    · exact window_view
  rw [quotient_eq] at hq
  have upper_cost : upper.cost=5*exponent+2 := Comp.doubleReal_cost _ _
  have lower_cost : readLower.cost=1 := rfl
  have exponent_min : 6≤exponent := by
    have h :=Nat.clog_mono_right 2 (show 8≤4*G.t by omega)
    norm_num at h
    dsimp only [exponent]
    omega
  have setup_cost : (buildStoredTExponent G.t).cost+1≤4*exponent+6 :=by
    have h:=buildStoredTExponent_cost G.t
    dsimp only [exponent]
    omega
  have exponent_positive : 1≤exponent := by
    have hpow := Nat.le_pow_clog (by norm_num : 1<2) (4*G.t)
    by_contra neg
    have zero : Nat.clog 2 (4*G.t)=0 := by dsimp only [exponent] at neg;omega
    rw [zero] at hpow
    norm_num at hpow
    omega
  have actual_cost : (buildStoredQuotientsStep G ht S sorted perm anchors positive spacing forest light k hk prev invariant).cost=
      (buildStoredTExponent G.t).cost+1+readLower.cost+contracted.cost+dropped.cost+upper.cost+window.cost+quotient.cost+1 := by
    simp only [buildStoredQuotientsStep,buildStoredTExponent_val,←two_mul,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,Nat.add_assoc,Nat.zero_add,Nat.add_zero,readLower,id]
    rfl
  have reference_cost : (StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors positive spacing
      (forest.map fun r =>(r.source,r.target)) light k hk prev.pairView invariant.reference).cost=
      referenceContract.cost+referenceDrop.cost+upper.cost+referenceWindow.cost+referenceQuotient.cost := by
    simp only [StoredSampleReference.buildQuotientsStep,Comp.bind_cost',Comp.pure_cost,add_zero,Nat.add_assoc]
    rfl
  rw [actual_cost,reference_cost,lower_cost,upper_cost]
  generalize hcc : contracted.cost=contractCost at hc ⊢
  generalize hdc : dropped.cost=dropCost at hd ⊢
  generalize hwc : window.cost=windowCost at hw ⊢
  generalize hqc : quotient.cost=quotientCost at hq ⊢
  omega

end SSSP.Routing
