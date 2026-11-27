import SSSP.Auxiliary.OwnerInitialSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

theorem ownerInitializeFamilies_pieces (I : OwnerSchedulerIndex D cert hmst)
    (fs : List (Fin I.F)) (st : OwnerSchedulerState D cert hmst I) (f : Fin I.F) :
    (ownerInitializeFamilies D cert hmst I fs st).val.pieces f =
      if f ∈ fs then [.unreg 0 (I.familySize f - 1)] else st.pieces f := by
  induction fs generalizing st with
  | nil => rfl
  | cons g rest ih =>
    simp only [ownerInitializeFamilies,Comp.bind_val',Comp.emitN_val,ih,List.mem_cons]
    by_cases hfg : f = g
    · subst g
      by_cases hm : f ∈ rest <;> simp [hm]
    · by_cases hm : f ∈ rest <;> simp [hm,hfg,Function.update_of_ne hfg]

theorem ownerSeedUpperBounds_pieces (I : OwnerSchedulerIndex D cert hmst)
    (vs : List (Fin (auxGraph D cert).n)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerSeedUpperBounds D cert hmst I vs st).val.pieces = st.pieces := by
  induction vs generalizing st with
  | nil => rfl
  | cons v rest ih => exact (ih _).trans (ownerPostPending_pieces D cert hmst I _ _ st)

theorem ownerSeedRootEdges_pieces (I : OwnerSchedulerIndex D cert hmst)
    (es : List (Fin (auxGraph D cert).m)) (st : OwnerSchedulerState D cert hmst I) :
    (ownerSeedRootEdges D cert hmst I es st).val.pieces = st.pieces := by
  induction es generalizing st with
  | nil => rfl
  | cons e rest ih => exact (ih _).trans (ownerPostPending_pieces D cert hmst I _ _ st)

/-- Every actual initial family sequence has one complete unregistered run. -/
theorem ownerInitialize_pieces (I : OwnerSchedulerIndex D cert hmst) (f : Fin I.F) :
    (ownerInitialize D cert hmst I).val.pieces f = [.unreg 0 (I.familySize f - 1)] := by
  simp only [ownerInitialize,Comp.bind_val',Comp.emitN_val,ownerSeedRootEdges_pieces,
    ownerSeedUpperBounds_pieces,ownerInitializeFamilies_pieces,List.mem_finRange,↓reduceIte]
end SSSP.Auxiliary
