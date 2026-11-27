import SSSP.Primitives.ForestLeafExpansionProperties

/-! Actual grafted terminal leaves remain leaves. Anchor and inner leaf
conditions are structural input facts, and injectivity follows from distinct
component-root anchors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.ForestLeafExpansion
open scoped Classical
variable {n k : ℕ} (base : RootedForest n) (inner : RootedForest k)
    (owner : Fin k→Fin n) (howner : ∀v p,inner.parent v=some p → owner p=owner v)

 theorem image_is_leaf
    (hroots : ∀a b,inner.parent a=none →inner.parent b=none → owner a=owner b →a=b)
    (hleaf : ∀r q,base.parent q≠some (owner r))
    (r : Fin k) (hr : ∀q,inner.parent q≠some r) :
    ∀q,(result base inner owner howner).parent q≠some (expandedLocalImage inner owner r) := by
  intro q
  refine Fin.addCases (fun q =>?_) (fun q =>?_) q
  · intro hp
    rw [parent_base] at hp
    cases hb : base.parent q with
    | none =>simp only [hb,Option.map_none] at hp;cases hp
    | some p =>
      simp only [hb,Option.map_some,Option.some.injEq] at hp
      cases hi : inner.parent r with
      | none =>
        have he : p=owner r := Fin.ext (by
          simpa only [expandedLocalImage,hi,Fin.val_castAdd] using congrArg Fin.val hp)
        exact hleaf r q (by rw [hb,he])
      | some parent =>
        have hh : p.val=n+r.val := by
          simpa only [expandedLocalImage,hi,Fin.val_castAdd,Fin.val_natAdd] using congrArg Fin.val hp
        have hp := p.isLt
        omega
  · intro hp
    rw [parent_fresh] at hp
    cases hi : inner.parent q with
    | none =>rw [hi] at hp;cases hp
    | some p =>
      rw [hi] at hp
      have he : expandedLocalImage inner owner p=expandedLocalImage inner owner r := Option.some.inj hp
      have hpr : p=r := image_injective inner owner hroots he
      exact hr q (by rw [hi,hpr])

end SSSP.Primitives.ForestLeafExpansion
