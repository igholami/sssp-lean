import SSSP.Evaluation.Hierarchy
import SSSP.Primitives.ParentDepthConstruction
import SSSP.Model.CertifiedBind

/-! Materialize normalization's depth and fixed-factor comparison arrays.

The parent-order algorithm reads parent pointers, not the semantic depth function.
Its depth argument is used only to prove that the parent graph is acyclic.
Returned parent depths cost at most `27*K+1`; the height pass initializes `K`
entries and performs one read, addition and write per entry. The empty case
returns immediately, so the complete prefix costs at most `32*K`.
Both arrays occur in the returned record's computational fields. Equality to
the input hierarchy is an erased certificate and is not used to replace those
arrays before the normalizer consumes them. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def doubledHierarchyHeights {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) : List (Fin H.K) → (Fin H.K → ℝ) → Comp (Fin H.K → ℝ)
  | [], values => Comp.pure values
  | u :: rest, values =>
    Comp.bind (Comp.emit .arrayRead (H.height u)) fun height =>
    Comp.bind (Comp.realAdd height height) fun doubled =>
    Comp.bind (Comp.emit .arrayWrite (Function.update values u doubled)) fun next =>
      doubledHierarchyHeights H rest next

theorem doubledHierarchyHeights_val {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (xs : List (Fin H.K)) (values : Fin H.K → ℝ)
    (u : Fin H.K) :
    (doubledHierarchyHeights H xs values).val u =
      if u ∈ xs then H.height u + H.height u else values u := by
  induction xs generalizing values with
  | nil => simp [doubledHierarchyHeights]
  | cons v rest ih =>
    simp only [doubledHierarchyHeights, Comp.bind_val', Comp.emit_val, Comp.realAdd_val, ih]
    by_cases hu : u ∈ rest
    · simp [hu]
    · by_cases huv : u = v
      · subst v; simp [hu]
      · simp [hu, huv, Function.update_apply]

theorem doubledHierarchyHeights_cost {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (xs : List (Fin H.K)) (values : Fin H.K → ℝ) :
    (doubledHierarchyHeights H xs values).cost = 3 * xs.length := by
  induction xs generalizing values with
  | nil => rfl
  | cons v rest ih =>
    simp only [doubledHierarchyHeights, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      Comp.realAdd_val, Comp.realAdd_cost, ih, List.length_cons]
    omega

noncomputable def buildStoredNormalizationInput {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hc0 : H.c0 = 2) : Comp {prepared : OrderedHierarchy D // prepared = H} :=
  if hK : H.K = 0 then Comp.pure ⟨H, rfl⟩ else
  let hrank : ∀ v p, H.parent v = some p → H.depth p < H.depth v :=
    fun v p hp => by have := H.depth_child v p hp; omega
  (buildParentDepths H.parent H.depth hrank).bindCertified fun depths hdepths =>
  (Comp.emitN .arrayWrite H.K (fun _ : Fin H.K => (0 : ℝ))).bindCertified fun initial _ =>
  (doubledHierarchyHeights H (List.finRange H.K) initial).bindCertified fun heights hheights =>
    have hd : depths = H.depth := by
      rw [hdepths]
      apply buildParentDepths_correct
      intro v
      cases hp : H.parent v with
      | none => exact H.depth_root v hp
      | some p => exact H.depth_child v p hp
    have hh : ∀ u, heights u = H.c0 * H.height u := by
      intro u
      rw [hheights, doubledHierarchyHeights_val]
      simp only [List.mem_finRange, ↓reduceIte, hc0]
      ring
    let prepared : OrderedHierarchy D := {
      H with
      depth := depths
      depth_root := by rw [hd]; exact H.depth_root
      depth_child := by rw [hd]; exact H.depth_child
      linkBoundHeight := heights
      linkBoundHeight_eq := hh }
    have heq : prepared = H := by
      have hhfun : heights = H.linkBoundHeight := by
        funext u
        rw [hh, H.linkBoundHeight_eq]
      dsimp only [prepared]
      cases hd
      cases hhfun
      rfl
    Comp.pure ⟨prepared, heq⟩

theorem buildStoredNormalizationInput_cost {phys : Multigraph} {D : StateGraph phys}
    (H : OrderedHierarchy D) (hc0 : H.c0 = 2) :
    (buildStoredNormalizationInput H hc0).cost ≤ 32 * H.K := by
  unfold buildStoredNormalizationInput
  split_ifs with hK
  · simp
  · let hrank : ∀ v p, H.parent v = some p → H.depth p < H.depth v :=
      fun v p hp => by have := H.depth_child v p hp; omega
    dsimp only [Comp.bindCertified, Comp.emitN, Comp.pure]
    simp only [Comp.cost, List.length_append, List.length_replicate,
      List.length_nil, Nat.add_zero]
    change (buildParentDepths H.parent H.depth hrank).cost +
      (H.K + (doubledHierarchyHeights H (List.finRange H.K) (fun _ => 0)).cost) ≤ 32 * H.K
    have hd := buildParentDepths_cost H.parent H.depth hrank
    rw [doubledHierarchyHeights_cost, List.length_finRange]
    omega

end SSSP.Evaluation
