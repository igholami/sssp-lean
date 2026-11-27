import SSSP.Routing.StoredSampleSweepData
import SSSP.Routing.StoredSamplingParameters
import SSSP.Routing.StoredSampleQuotientAtRefinement

/-! One actual retained-record band step. Only the proof certificate projects
records to the paper's pair-list sweep. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def buildStoredQuotientsStep (G : PivotGraph) (ht : 2≤G.t) (S : SampleGraph G.t)
    (sorted : List (SampledEdgeRecord G))
    (perm : (sorted.map fun r =>(r.source,r.target)).Perm S.edgeList)
    (anchors : List ℝ) (positive : ∀a∈anchors,0<a)
    (spacing : ∀i (hi : i+1<anchors.length),(TParam G.t : ℝ)*anchors[i]≤anchors[i+1])
    (forest : List (SampledEdgeRecord G))
    (light : ∀(W : ℝ)(x y : Fin G.t),SubReachable (S.E.filter fun e =>S.w e<W) x y ↔
      SubReachable (((forest.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).toFinset.filter fun e =>S.w e<W) x y)
    (k : ℕ) (hk : k+1≤anchors.length)
    (prev : StoredSampleSweepRes G S anchors k)
    (invariant : StoredSampleSweepInv S sorted forest anchors k (by omega) prev.state) :
    Comp {out : StoredSampleSweepRes G S anchors (k+1) // StoredSampleSweepInv S sorted forest anchors (k+1) hk out.state} := by
  let exponentRead :=buildStoredTExponent G.t
  let doubled :=Comp.emit .wordAdd (exponentRead.val.val+exponentRead.val.val)
  let exponent :=doubled.val
  have exponent_eq : exponent=2*Nat.clog 2 (4*G.t) :=by
    simp only [exponent,doubled,Comp.emit_val,exponentRead,buildStoredTExponent_val];omega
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
    simpa only [lower,readLower,Comp.emit_val,upper,exponent_eq,StoredSampleSweepRes.pairView,StoredSampleSweepState.pairView] using certificate.1 x y
  have window_nodup : ((window.val.map fun r =>(r.source,r.target)).map fun p =>s(p.1,p.2)).Nodup := by
    rw [window_view]
    simpa only [lower,readLower,Comp.emit_val,upper,exponent_eq,StoredSampleSweepRes.pairView,StoredSampleSweepState.pairView] using certificate.2.1
  have window_members : ∀e : Sym2 (Fin G.t),(∃p∈window.val.map (fun r =>(r.source,r.target)),s(p.1,p.2)=e) ↔
      e∈S.E ∧ lower/(TParam G.t : ℝ)^2≤S.w e ∧ S.w e≤(TParam G.t : ℝ)^2*lower := by
    intro edge
    rw [window_view]
    simpa only [lower,readLower,Comp.emit_val,upper,exponent_eq,StoredSampleSweepRes.pairView,StoredSampleSweepState.pairView] using certificate.2.2 edge
  let quotient := buildStoredSampleQuotientAt G S lower lower_positive contracted.val.1 connectivity
    window.val window_weights window_nodup window_members
  let band : Fin anchors.length := ⟨k,by omega⟩
  let item : QuotientData S anchors[band.val] := quotient.val
  let stored := Comp.emit .arrayWrite (Function.update prev.cache band (some item))
  have present : ∀(index : Fin anchors.length),index.val<k+1→(stored.val index).isSome=true := by
    intro index bound
    by_cases same : index=band
    · subst index
      simp only [stored,Comp.emit_val,Function.update_self,Option.isSome_some]
    · have earlier : index.val<k := by
        have ne : index.val≠k := fun eq =>same (Fin.ext eq)
        omega
      simp only [stored,Comp.emit_val,Function.update_of_ne same]
      exact prev.present index earlier
  let out : StoredSampleSweepRes G S anchors (k+1) :=
    ⟨stored.val,present,⟨contracted.val.1,contracted.val.2,dropped.val⟩⟩
  have next_view : out.state.pairView=
      (StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors
        positive spacing (forest.map fun r =>(r.source,r.target)) light k hk prev.pairView invariant.reference).val.1.state := by
    have components := congrArg Prod.fst contraction_view
    have remaining := congrArg Prod.snd contraction_view
    dsimp only at components remaining
    change (⟨contracted.val.1,contracted.val.2.map (fun r =>(r.source,r.target)),dropped.val.map (fun r =>(r.source,r.target))⟩ : StoredSampleReference.SweepState G.t)=
      ⟨(contractBelow S.w (2*Nat.clog 2 (4*G.t)) lower prev.state.uf (prev.state.remForest.map fun r =>(r.source,r.target))).val.1,
        (contractBelow S.w (2*Nat.clog 2 (4*G.t)) lower prev.state.uf (prev.state.remForest.map fun r =>(r.source,r.target))).val.2,
        (dropBelow S.w (2*Nat.clog 2 (4*G.t)) lower (prev.state.remSorted.map fun r =>(r.source,r.target))).val⟩
    rw [components,remaining,drop_view]
    simp only [exponent_eq]
  have next_invariant : StoredSampleSweepInv S sorted forest anchors (k+1) hk out.state := by
    constructor
    · rw [next_view]
      exact (StoredSampleReference.buildQuotientsStep ht S (sorted.map fun r =>(r.source,r.target)) perm anchors
        positive spacing (forest.map fun r =>(r.source,r.target)) light k hk prev.pairView invariant.reference).val.property
    · intro r member
      exact invariant.forest_weights r ((contractStoredBelow_records_sublist G exponent lower prev.state.uf prev.state.remForest).subset member)
    · exact dropped_weights
  exact ⟨⟨out,next_invariant⟩,exponentRead.trace++doubled.trace++readLower.trace++contracted.trace++dropped.trace++upper.trace++window.trace++quotient.trace++stored.trace⟩

end SSSP.Routing
