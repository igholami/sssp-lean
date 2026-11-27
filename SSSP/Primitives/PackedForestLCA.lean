import SSSP.Primitives.ParentMergeLCA

/-! LCA transport through actual dense retained-node packing. -/
set_option autoImplicit false
namespace SSSP.Primitives
open scoped Classical

 theorem RootedForest.ancestorUp_embed {n k : ℕ} (raw : RootedForest n) (packed : RootedForest k)
    (embed : Fin k → Fin n) (hp : ∀u,raw.parent (embed u)=(packed.parent u).map embed)
    (u : Fin k) (steps : ℕ) :
    raw.ancestorUp (embed u) steps=embed (packed.ancestorUp u steps) := by
  induction steps generalizing u with
  | zero => rfl
  | succ steps ih =>
    cases h : packed.parent u with
    | none =>
      have hr : raw.parent (embed u)=none := by simpa only [h,Option.map_none] using hp u
      simp only [RootedForest.ancestorUp,hr,h]
    | some p =>
      have hr : raw.parent (embed u)=some (embed p) := by simpa only [h,Option.map_some] using hp u
      simp only [RootedForest.ancestorUp,hr,h]
      exact ih p

 theorem RootedForest.ancestorAt_embed {n k : ℕ} (raw : RootedForest n) (packed : RootedForest k)
    (embed : Fin k → Fin n) (hp : ∀u,raw.parent (embed u)=(packed.parent u).map embed)
    (hd : ∀u,raw.depth (embed u)=packed.depth u) (u : Fin k) (depth : ℕ) :
    raw.ancestorAt (embed u) depth=embed (packed.ancestorAt u depth) := by
  simp only [RootedForest.ancestorAt,hd,raw.ancestorUp_embed packed embed hp]

 theorem RootedForest.isAncestor_embed_iff {n k : ℕ} (raw : RootedForest n) (packed : RootedForest k)
    (embed : Fin k → Fin n) (hinj : Function.Injective embed)
    (hp : ∀u,raw.parent (embed u)=(packed.parent u).map embed)
    (hd : ∀u,raw.depth (embed u)=packed.depth u) (a u : Fin k) :
    packed.IsAncestor a u ↔ raw.IsAncestor (embed a) (embed u) := by
  simp only [RootedForest.IsAncestor,hd,raw.ancestorAt_embed packed embed hp hd,hinj.eq_iff]

 theorem RootedForest.ancestor_embed_range {n k : ℕ} (raw : RootedForest n) (packed : RootedForest k)
    (embed : Fin k → Fin n) (hp : ∀u,raw.parent (embed u)=(packed.parent u).map embed)
    (hd : ∀u,raw.depth (embed u)=packed.depth u) (a : Fin n) (u : Fin k)
    (ha : raw.IsAncestor a (embed u)) : ∃b,embed b=a := by
  exact ⟨packed.ancestorAt u (raw.depth a),
    (raw.ancestorAt_embed packed embed hp hd u (raw.depth a)).symm.trans ha.2⟩

 theorem RootedForest.lca_embed {n k : ℕ} (raw : RootedForest n) (packed : RootedForest k)
    (embed : Fin k → Fin n) (hinj : Function.Injective embed)
    (hp : ∀u,raw.parent (embed u)=(packed.parent u).map embed)
    (hd : ∀u,raw.depth (embed u)=packed.depth u) (u v : Fin k) :
    (packed.lca u v).map embed=raw.lca (embed u) (embed v) := by
  have ha := raw.isAncestor_embed_iff packed embed hinj hp hd
  cases hr : raw.lca (embed u) (embed v) with
  | none =>
    have hn : packed.lca u v=none := by
      by_contra hne
      obtain ⟨a,hw⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨hau,hav⟩ := packed.lca_is_common_ancestor hw
      have hc : raw.sameComponent (embed u) (embed v) :=
        (raw.rootOf_eq_of_isAncestor ((ha a u).mp hau)).trans
          (raw.rootOf_eq_of_isAncestor ((ha a v).mp hav)).symm
      exact (raw.lca_eq_none_iff _ _).mp hr hc
    simp only [hn,Option.map_none]
  | some w =>
    obtain ⟨hwu,hwv⟩ := raw.lca_is_common_ancestor hr
    obtain ⟨a,he⟩ := raw.ancestor_embed_range packed embed hp hd w u hwu
    have hl : packed.lca u v=some a := by
      apply packed.lca_eq_some_of_candidate u v a
      · exact (ha a u).mpr (he.symm ▸ hwu)
      · exact (ha a v).mpr (he.symm ▸ hwv)
      · intro b hbu hbv
        apply (ha b a).mpr
        rw [he]
        exact raw.lca_isAncestor_of_common hr ((ha b u).mp hbu) ((ha b v).mp hbv)
    simp only [hl,Option.map_some,he]

end SSSP.Primitives
