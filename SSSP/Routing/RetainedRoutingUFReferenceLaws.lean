import SSSP.Routing.RetainedRoutingUFMergeRefinement

/-! Erased reference equalities used to transfer the existing union invariant
and potential analysis to the scalar-column implementation. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingMergedReference_slUnion_left {r : ℕ} (reference : SmallLargeUF r)
    (u v : Fin r) (distinct : reference.comp u≠reference.comp v)
    (small : (reference.members (reference.comp u)).length≤(reference.members (reference.comp v)).length) :
    (slUnion reference u v).val.2.2.2=routingMergedReference reference (reference.comp u) (reference.comp v) :=by
  have labels : (relabelList reference.comp (reference.comp v) (reference.members (reference.comp u))).val=
      fun x=>if x∈reference.members (reference.comp u) then reference.comp v else reference.comp x :=by
    funext x
    exact relabelList_val _ _ _ x
  simp only [slUnion,Comp.bind_val',Comp.emitN_val,distinct,↓reduceIte,small,labels]
  unfold routingMergedReference
  congr 1
  funext c
  by_cases a : c=reference.comp u
  · subst c
    simp
  · by_cases b : c=reference.comp v
    · subst c
      simp [Ne.symm distinct]
    · simp [a,b]

 theorem routingMergedReference_slUnion_right {r : ℕ} (reference : SmallLargeUF r)
    (u v : Fin r) (distinct : reference.comp u≠reference.comp v)
    (small : ¬(reference.members (reference.comp u)).length≤(reference.members (reference.comp v)).length) :
    (slUnion reference u v).val.2.2.2=routingMergedReference reference (reference.comp v) (reference.comp u) :=by
  have labels : (relabelList reference.comp (reference.comp u) (reference.members (reference.comp v))).val=
      fun x=>if x∈reference.members (reference.comp v) then reference.comp u else reference.comp x :=by
    funext x
    exact relabelList_val _ _ _ x
  simp only [slUnion,Comp.bind_val',Comp.emitN_val,distinct,↓reduceIte,small,labels]
  unfold routingMergedReference
  congr 1
  funext c
  by_cases a : c=reference.comp v
  · subst c
    simp
  · by_cases b : c=reference.comp u
    · subst c
      simp [distinct]
    · simp [a,b]

end SSSP.Routing
