import SSSP.Auxiliary.OwnerExits

set_option autoImplicit false
namespace SSSP.Auxiliary
open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing

@[simp] theorem ownerExitDirection_val {n : ℕ} (p1 p2 : Fin n) (upper lower : ℝ) :
    (ownerExitDirection p1 p2 upper lower).val = decide (p1 = p2 ∨ 16 * upper < lower) := by
  classical
  by_cases hp : p1 = p2 <;>
    norm_num [ownerExitDirection, hp, Comp.realLt, Comp.doubleReal_val]

@[simp] theorem ownerExitOffer_val {n : ℕ} (v : Fin n) (z weight upper : ℝ) :
    (ownerExitOffer v z weight upper).val =
      if z + weight ≤ upper then some (v, z + weight) else none := by
  classical
  by_cases hh : z + weight ≤ upper <;> simp [ownerExitOffer, Comp.realLe, hh]

@[simp] theorem ownerExitAfterRoot_val {n : ℕ} (v p1 p2 : Fin n)
    (z upperTail upperHead lowerHead weight : ℝ) :
    (ownerExitAfterRoot v p1 p2 z upperTail upperHead lowerHead weight).val =
      if 0 ≤ z ∧ z ≤ upperTail ∧ (p1 = p2 ∨ 16 * upperTail < lowerHead) ∧ z + weight ≤ upperHead
      then some (v, z + weight) else none := by
  classical
  by_cases hz : 0 ≤ z <;> by_cases ht : z ≤ upperTail <;>
    by_cases hd : p1 = p2 ∨ 16 * upperTail < lowerHead <;>
    by_cases hh : z + weight ≤ upperHead <;>
    simp [ownerExitAfterRoot, Comp.realLe, hz, ht, hd, hh]

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

theorem checkOwnerExit_val (I : OwnerExitIndex D cert)
    (u : Fin (auxGraph D cert).n) (e : Fin (auxGraph D cert).m) (z : ℝ)
    (he : e ∈ (auxGraph D cert).adj u) :
    (checkOwnerExit D cert I u e z).val =
      if interatomOfferRetained D cert u (ownerExitHead D cert u e) e z
      then some (ownerExitHead D cert u e, z + (auxGraph D cert).w e) else none := by
  classical
  have hs := ownerExitHead_step D cert he
  have hi : I.internal e = decide (e ∈ atomEdgeSet D cert) := by
    by_cases hm : e ∈ atomEdgeSet D cert
    · simp only [hm, decide_true]
      exact (I.internal_eq e).mpr hm
    · have hf : I.internal e = false := Bool.eq_false_iff.mpr (fun h => hm ((I.internal_eq e).mp h))
      simp only [hf, hm, decide_false]
  simp only [checkOwnerExit, Comp.bind_val', Comp.emit_val, Comp.emitN_val,
    decide_eq_true_eq, ownerExitAfterRoot_val, I.upper_eq, I.lower_eq, I.piece_eq, hi]
  by_cases hr : u = auxRoot D cert ∨ ownerExitHead D cert u e = auxRoot D cert <;>
    by_cases hm : e ∈ atomEdgeSet D cert <;>
    by_cases hz : 0 ≤ z <;> by_cases ht : z ≤ auxR D cert u <;>
    by_cases hd : interatomDirectionAllowed D cert u (ownerExitHead D cert u e) <;>
    by_cases hh : z + (auxGraph D cert).w e ≤ auxR D cert (ownerExitHead D cert u e) <;>
    by_cases hforward : (auxGraph D cert).u e = u <;>
    simp_all [ownerExitHead, interatomOfferRetained, interatomDirectionAllowed,
      Comp.bind_val', Comp.emit_val, Comp.pure_val, apply_ite]
  all_goals tauto

theorem scanOwnerExits_val (I : OwnerExitIndex D cert)
    (u : Fin (auxGraph D cert).n) (z : ℝ)
    (es : List (Fin (auxGraph D cert).m)) (offers : List (Fin (auxGraph D cert).n × ℝ)) :
    (scanOwnerExits D cert I u z es offers).val =
      (es.filterMap fun e => (checkOwnerExit D cert I u e z).val).reverse ++ offers := by
  induction es generalizing offers with
  | nil => rfl
  | cons e rest ih =>
    simp only [scanOwnerExits, Comp.bind_val', List.filterMap_cons]
    cases hcheck : (checkOwnerExit D cert I u e z).val with
    | none => simpa only [hcheck] using ih offers
    | some p =>
      simpa only [hcheck, Comp.bind_val', Comp.emit_val, List.reverse_cons,
        List.append_assoc, List.singleton_append] using ih (p :: offers)

end SSSP.Auxiliary
