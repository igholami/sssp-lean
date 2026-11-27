import SSSP.Primitives.ForestLeafExpansion

/-! Ancestry and LCA preservation for the actually returned grafted forest.
The global forest is preserved. Inner ancestry is preserved under the stated
root-anchor injectivity and leaf-anchor conditions; these are structural
preconditions, not assumed preservation conclusions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Primitives.ForestLeafExpansion
open SSSP.Model
open scoped Classical
variable {n k : ℕ} (base : RootedForest n) (inner : RootedForest k)
  (owner : Fin k → Fin n)
  (howner : ∀v p,inner.parent v=some p → owner p=owner v)

noncomputable abbrev result : RootedForest (n+k) := (buildExpandedForest base inner owner howner).val
local notation "E" => result base inner owner howner
local notation "image" => expandedLocalImage inner owner
local notation "embed" => Fin.castAdd k

@[simp] theorem parent_base (v : Fin n) : (E).parent (embed v)=(base.parent v).map embed := by
  change ((buildDependentTable (readExpandedNode base inner owner)).val (embed v)).1=_
  rw [buildDependentTable_val,readExpandedNode_val,expandedNodeSpec_base]
@[simp] theorem depth_base (v : Fin n) : (E).depth (embed v)=base.depth v := by
  change ((buildDependentTable (readExpandedNode base inner owner)).val (embed v)).2=_
  rw [buildDependentTable_val,readExpandedNode_val,expandedNodeSpec_base]
@[simp] theorem parent_fresh (v : Fin k) : (E).parent (Fin.natAdd n v)=
    match inner.parent v with | none => none | some p => some (image p) := by
  change ((buildDependentTable (readExpandedNode base inner owner)).val (Fin.natAdd n v)).1=_
  rw [buildDependentTable_val,readExpandedNode_val,expandedNodeSpec_fresh]
  cases inner.parent v <;> rfl
@[simp] theorem depth_image (v : Fin k) : (E).depth (image v)=base.depth (owner v)+inner.depth v := by
  change ((buildDependentTable (readExpandedNode base inner owner)).val (image v)).2=_
  rw [buildDependentTable_val,readExpandedNode_val,expandedLocalImage_depth]

theorem parent_image {v p : Fin k} (hp : inner.parent v=some p) : (E).parent (image v)=some (image p) := by
  simp only [expandedLocalImage,hp,parent_fresh]

theorem ancestorUp_base (v : Fin n) (t : ℕ) : (E).ancestorUp (embed v) t=embed (base.ancestorUp v t) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [RootedForest.ancestorUp,parent_base]
    cases hp : base.parent v with
    | none => simp only [Option.map_none]
    | some p => simpa only [hp,Option.map_some] using ih p

theorem ancestorAt_base (v : Fin n) (depth : ℕ) : (E).ancestorAt (embed v) depth=embed (base.ancestorAt v depth) := by
  simp only [RootedForest.ancestorAt,depth_base,ancestorUp_base]

theorem rootOf_base (v : Fin n) : (E).rootOf (embed v)=embed (base.rootOf v) :=
  ancestorAt_base base inner owner howner v 0

theorem ancestor_base_iff (a v : Fin n) : (E).IsAncestor (embed a) (embed v) ↔ base.IsAncestor a v := by
  simp only [RootedForest.IsAncestor,depth_base,ancestorAt_base]
  constructor
  · rintro ⟨hd,he⟩
    exact ⟨hd,Fin.ext (congrArg (fun x : Fin (n+k) => x.val) he)⟩
  · rintro ⟨hd,he⟩
    exact ⟨hd,congrArg embed he⟩

theorem ancestor_of_base_iff (x : Fin (n+k)) (v : Fin n) :
    (E).IsAncestor x (embed v) ↔ ∃a,base.IsAncestor a v ∧ embed a=x := by
  constructor
  · intro h
    have hd : (E).depth x≤ base.depth v := by simpa only [depth_base] using h.1
    refine ⟨base.ancestorAt v ((E).depth x),base.isAncestor_ancestorAt hd,?_⟩
    simpa only [ancestorAt_base] using h.2
  · rintro ⟨a,ha,rfl⟩
    exact (ancestor_base_iff base inner owner howner a v).mpr ha

include howner in
theorem owner_ancestorUp (v : Fin k) (t : ℕ) : owner (inner.ancestorUp v t)=owner v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    cases hp : inner.parent v with
    | none => simp only [RootedForest.ancestorUp,hp]
    | some p => rw [inner.ancestorUp_parent hp,ih p,howner v p hp]

include howner in
theorem owner_of_ancestor {a v : Fin k} (ha : inner.IsAncestor a v) : owner a=owner v := by
  rw [←ha.2]
  exact owner_ancestorUp inner owner howner v _

theorem ancestorUp_image (v : Fin k) (t : ℕ) (ht : t≤ inner.depth v) :
    (E).ancestorUp (image v) t=image (inner.ancestorUp v t) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    cases hp : inner.parent v with
    | none => have := inner.depth_root v hp;omega
    | some p =>
      rw [(E).ancestorUp_parent (parent_image base inner owner howner hp),inner.ancestorUp_parent hp]
      exact ih p (by have:=inner.depth_parent v p hp;omega)

theorem ancestorAt_image (v : Fin k) (depth : ℕ) (hd : depth≤ inner.depth v) :
    (E).ancestorAt (image v) (base.depth (owner v)+depth)=image (inner.ancestorAt v depth) := by
  unfold RootedForest.ancestorAt
  rw [depth_image]
  have he : base.depth (owner v)+inner.depth v-(base.depth (owner v)+depth)=inner.depth v-depth := by omega
  rw [he,ancestorUp_image base inner owner howner v _ (by omega)]

theorem ancestor_image_of_ancestor {a v : Fin k} (ha : inner.IsAncestor a v) :
    (E).IsAncestor (image a) (image v) := by
  have ho := owner_of_ancestor inner owner howner ha
  constructor
  · rw [depth_image,depth_image,ho]
    exact Nat.add_le_add_left ha.1 _
  · rw [depth_image,ho,ancestorAt_image base inner owner howner v _ ha.1,ha.2]

theorem image_eq_base_iff (v : Fin k) (a : Fin n) :
    image v=embed a ↔ inner.parent v=none ∧ owner v=a := by
  cases hp : inner.parent v with
  | none =>
    simp only [expandedLocalImage,hp,true_and]
    constructor
    · intro h;exact Fin.ext (congrArg (fun x : Fin (n+k) => x.val) h)
    · intro h;exact congrArg embed h
  | some p =>
    simp only [expandedLocalImage,hp,reduceCtorEq,false_and,iff_false]
    intro h
    have he := congrArg (fun x : Fin (n+k) => x.val) h
    have ha := a.isLt
    simp only [Fin.val_natAdd,Fin.val_castAdd] at he
    omega

/-- Every ancestor of an inner image is either an inner ancestor image or an
old global ancestor of its attachment terminal. -/
theorem ancestor_image_cases {x : Fin (n+k)} {v : Fin k} (ha : (E).IsAncestor x (image v)) :
    (∃a,inner.IsAncestor a v ∧ image a=x) ∨ (∃a,base.IsAncestor a (owner v) ∧ embed a=x) := by
  have hgen : ∀d (v : Fin k),inner.depth v=d → (E).IsAncestor x (image v) →
      (∃a,inner.IsAncestor a v ∧ image a=x) ∨ (∃a,base.IsAncestor a (owner v) ∧ embed a=x) := by
    intro d
    induction d with
    | zero =>
      intro v hd ha
      cases hp : inner.parent v with
      | none =>
        right
        have he : image v=embed (owner v) := by simp only [expandedLocalImage,hp]
        rw [he] at ha
        exact (ancestor_of_base_iff base inner owner howner x (owner v)).mp ha
      | some p => have:=inner.depth_parent v p hp;omega
    | succ d ih =>
      intro v hd ha
      cases hp : inner.parent v with
      | none => have:=inner.depth_root v hp;omega
      | some p =>
        by_cases he : x=image v
        · exact Or.inl ⟨v,inner.isAncestor_refl v,he.symm⟩
        · have hap := (E).isAncestor_of_parent_ne (parent_image base inner owner howner hp) ha he
          have hdp : inner.depth p=d := by have:=inner.depth_parent v p hp;omega
          rcases ih p hdp hap with ⟨a,ha,he⟩ | ⟨a,ha,he⟩
          · exact Or.inl ⟨a,inner.isAncestor_trans ha (inner.isAncestor_parent hp),he⟩
          · exact Or.inr ⟨a,by simpa only [howner v p hp] using ha,he⟩
  exact hgen _ v rfl ha

theorem ancestor_base_image_iff (a : Fin n) (v : Fin k) :
    (E).IsAncestor (embed a) (image v) ↔ base.IsAncestor a (owner v) := by
  constructor
  · intro h
    rcases ancestor_image_cases base inner owner howner h with ⟨u,hu,he⟩ | ⟨b,hb,he⟩
    · have howneru := (image_eq_base_iff inner owner u a).mp he
      have ho := owner_of_ancestor inner owner howner hu
      have hae : a=owner v := howneru.2.symm.trans ho
      rw [hae]
      exact base.isAncestor_refl _
    · have hba : b=a := Fin.ext (congrArg (fun x : Fin (n+k) => x.val) he)
      simpa only [hba] using hb
  · intro h
    have hr : inner.IsAncestor (inner.rootOf v) v := inner.isAncestor_rootOf v
    have hroot := ancestor_image_of_ancestor base inner owner howner hr
    have himage : image (inner.rootOf v)=embed (owner v) := by
      simp only [expandedLocalImage,inner.parent_rootOf]
      rw [owner_of_ancestor inner owner howner hr]
    rw [himage] at hroot
    exact (E).isAncestor_trans ((ancestor_base_iff base inner owner howner a (owner v)).mpr h) hroot

theorem rootOf_image (v : Fin k) : (E).rootOf (image v)=embed (base.rootOf (owner v)) := by
  have hu := ancestorUp_image base inner owner howner v (inner.depth v) (le_refl _)
  have hi : image (inner.ancestorUp v (inner.depth v))=embed (owner v) := by
    simp only [expandedLocalImage,inner.parent_ancestorUp_depth]
    rw [owner_ancestorUp inner owner howner]
  rw [hi] at hu
  calc
    (E).rootOf (image v)=(E).rootOf ((E).ancestorUp (image v) (inner.depth v)) :=
      ((E).rootOf_ancestorUp _ _).symm
    _ = (E).rootOf (embed (owner v)) := congrArg (E).rootOf hu
    _ = embed (base.rootOf (owner v)) := rootOf_base base inner owner howner _

theorem lca_base (u v : Fin n) : (E).lca (embed u) (embed v)=(base.lca u v).map embed := by
  cases hb : base.lca u v with
  | none =>
    simp only [Option.map_none]
    apply ((E).lca_eq_none_iff _ _).mpr
    intro hs
    have he : (E).rootOf (embed u)=(E).rootOf (embed v) := hs
    rw [rootOf_base,rootOf_base] at he
    exact (base.lca_eq_none_iff u v).mp hb (Fin.ext (congrArg (fun x : Fin (n+k) => x.val) he))
  | some w =>
    simp only [Option.map_some]
    have hw := base.lca_is_common_ancestor hb
    apply (E).lca_unique ((ancestor_base_iff base inner owner howner w u).mpr hw.1)
      ((ancestor_base_iff base inner owner howner w v).mpr hw.2)
    intro x hxu hxv
    obtain ⟨a,ha,he⟩ := (ancestor_of_base_iff base inner owner howner x u).mp hxu
    rw [←he] at hxv ⊢
    have hav := (ancestor_base_iff base inner owner howner a v).mp hxv
    rw [depth_base,depth_base]
    exact base.lca_greatest_depth hb a ha hav

private theorem leaf_ancestor_eq {s : ℕ} (F : RootedForest s) (leaf : Fin s)
    (hleaf : ∀q,F.parent q≠some leaf) {v : Fin s} (ha : F.IsAncestor leaf v) : leaf=v := by
  by_contra hne
  have hd : F.depth leaf+1≤ F.depth v := by
    have hh := ha.1
    have hneq : F.depth leaf≠F.depth v := fun he =>
      hne (F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) he)
    omega
  let child := F.ancestorAt v (F.depth leaf+1)
  have hchild : F.IsAncestor child v := F.isAncestor_ancestorAt hd
  have hdchild : F.depth child=F.depth leaf+1 := F.depth_ancestorAt hd
  cases hp : F.parent child with
  | none => have := F.depth_root child hp;omega
  | some p =>
    have hdp := F.depth_parent child p hp
    have hpv := F.isAncestor_trans (F.isAncestor_parent hp) hchild
    have he : p=leaf := F.isAncestor_of_eq_depth hpv ha (by omega)
    exact hleaf child (he ▸ hp)

theorem image_injective
    (hroots : ∀a b,inner.parent a=none → inner.parent b=none → owner a=owner b → a=b) :
    Function.Injective image := by
  intro a b he
  cases ha : inner.parent a with
  | none =>
    cases hb : inner.parent b with
    | none =>
      simp only [expandedLocalImage,ha,hb] at he
      exact hroots a b ha hb (Fin.ext (congrArg (fun x : Fin (n+k) => x.val) he))
    | some p =>
      simp only [expandedLocalImage,ha,hb] at he
      have hh := congrArg (fun x : Fin (n+k) => x.val) he
      have hn := (owner a).isLt
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
      omega
  | some p =>
    cases hb : inner.parent b with
    | none =>
      simp only [expandedLocalImage,ha,hb] at he
      have hh := congrArg (fun x : Fin (n+k) => x.val) he
      have hn := (owner b).isLt
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
      omega
    | some q =>
      simp only [expandedLocalImage,ha,hb] at he
      apply Fin.ext
      have hh := congrArg (fun x : Fin (n+k) => x.val) he
      simp only [Fin.val_natAdd] at hh
      omega

theorem ancestor_image_iff
    (hroots : ∀a b,inner.parent a=none → inner.parent b=none → owner a=owner b → a=b)
    (hleaf : ∀r q,base.parent q≠some (owner r)) (a v : Fin k) :
    (E).IsAncestor (image a) (image v) ↔ inner.IsAncestor a v := by
  constructor
  · intro h
    rcases ancestor_image_cases base inner owner howner h with ⟨b,hb,he⟩ | ⟨b,hb,he⟩
    · have hba := image_injective inner owner hroots he
      simpa only [hba] using hb
    · have ha := (image_eq_base_iff inner owner a b).mp he.symm
      have hac : base.IsAncestor (owner a) (owner v) := by simpa only [←ha.2] using hb
      have hoe : owner a=owner v := leaf_ancestor_eq base (owner a) (hleaf a) hac
      have hr : owner (inner.rootOf v)=owner v :=
        owner_of_ancestor inner owner howner (inner.isAncestor_rootOf v)
      have har : a=inner.rootOf v := hroots a _ ha.1 (inner.parent_rootOf v) (hoe.trans hr.symm)
      simpa only [har] using inner.isAncestor_rootOf v
  · exact ancestor_image_of_ancestor base inner owner howner

theorem lca_image_some
    (hroots : ∀a b,inner.parent a=none → inner.parent b=none → owner a=owner b → a=b)
    (hleaf : ∀r q,base.parent q≠some (owner r)) {u v w : Fin k}
    (hw : inner.lca u v=some w) :
    (E).lca (image u) (image v)=some (image w) := by
  have hcommon := inner.lca_is_common_ancestor hw
  apply (E).lca_unique (ancestor_image_of_ancestor base inner owner howner hcommon.1)
    (ancestor_image_of_ancestor base inner owner howner hcommon.2)
  intro x hxu hxv
  rcases ancestor_image_cases base inner owner howner hxu with ⟨a,ha,he⟩ | ⟨a,ha,he⟩
  · rw [←he] at hxv ⊢
    have hav := (ancestor_image_iff base inner owner howner hroots hleaf a v).mp hxv
    have hd := inner.lca_greatest_depth hw a ha hav
    have ho : owner a=owner w := (owner_of_ancestor inner owner howner ha).trans
      (owner_of_ancestor inner owner howner hcommon.1).symm
    rw [depth_image,depth_image,ho]
    exact Nat.add_le_add_left hd _
  · rw [←he,depth_base,depth_image]
    have ho := owner_of_ancestor inner owner howner hcommon.1
    rw [ho]
    have hd := ha.1
    omega

theorem lca_image_none
    (hroots : ∀a b,inner.parent a=none → inner.parent b=none → owner a=owner b → a=b)
    (hleaf : ∀r q,base.parent q≠some (owner r)) {u v : Fin k}
    (hn : inner.lca u v=none) :
    (E).lca (image u) (image v)=(base.lca (owner u) (owner v)).map embed := by
  cases hb : base.lca (owner u) (owner v) with
  | none =>
    simp only [Option.map_none]
    apply ((E).lca_eq_none_iff _ _).mpr
    intro hs
    have he : (E).rootOf (image u)=(E).rootOf (image v) := hs
    rw [rootOf_image,rootOf_image] at he
    exact (base.lca_eq_none_iff (owner u) (owner v)).mp hb
      (Fin.ext (congrArg (fun x : Fin (n+k) => x.val) he))
  | some w =>
    simp only [Option.map_some]
    have hcommon := base.lca_is_common_ancestor hb
    apply (E).lca_unique ((ancestor_base_image_iff base inner owner howner w u).mpr hcommon.1)
      ((ancestor_base_image_iff base inner owner howner w v).mpr hcommon.2)
    intro x hxu hxv
    rcases ancestor_image_cases base inner owner howner hxu with ⟨a,ha,he⟩ | ⟨a,ha,he⟩
    · rw [←he] at hxv
      have hav := (ancestor_image_iff base inner owner howner hroots hleaf a v).mp hxv
      exact False.elim ((inner.lca_eq_none_iff u v).mp hn
        ((inner.sameComponent_iff_exists_common u v).mpr ⟨a,ha,hav⟩))
    · rw [←he] at hxv ⊢
      have hav := (ancestor_base_image_iff base inner owner howner a v).mp hxv
      rw [depth_base,depth_base]
      exact base.lca_greatest_depth hb a ha hav

/-- Same-component inner LCAs stay inner; cross-component LCAs are the LCAs
of their global attachment terminals. -/
theorem lca_image
    (hroots : ∀a b,inner.parent a=none → inner.parent b=none → owner a=owner b → a=b)
    (hleaf : ∀r q,base.parent q≠some (owner r)) (u v : Fin k) :
    (E).lca (image u) (image v)=
      match inner.lca u v with
      | some w => some (image w)
      | none => (base.lca (owner u) (owner v)).map embed := by
  cases hi : inner.lca u v with
  | none => exact lca_image_none base inner owner howner hroots hleaf hi
  | some w => exact lca_image_some base inner owner howner hroots hleaf hi

theorem lca_base_image (u : Fin n) (v : Fin k) :
    (E).lca (embed u) (image v)=(base.lca u (owner v)).map embed := by
  cases hb : base.lca u (owner v) with
  | none =>
    simp only [Option.map_none]
    apply ((E).lca_eq_none_iff _ _).mpr
    intro hs
    have he : (E).rootOf (embed u)=(E).rootOf (image v) := hs
    rw [rootOf_base,rootOf_image] at he
    exact (base.lca_eq_none_iff u (owner v)).mp hb
      (Fin.ext (congrArg (fun x : Fin (n+k) => x.val) he))
  | some w =>
    simp only [Option.map_some]
    have hcommon := base.lca_is_common_ancestor hb
    apply (E).lca_unique ((ancestor_base_iff base inner owner howner w u).mpr hcommon.1)
      ((ancestor_base_image_iff base inner owner howner w v).mpr hcommon.2)
    intro x hxu hxv
    obtain ⟨a,ha,he⟩ := (ancestor_of_base_iff base inner owner howner x u).mp hxu
    rw [←he] at hxv ⊢
    have hav := (ancestor_base_image_iff base inner owner howner a v).mp hxv
    rw [depth_base,depth_base]
    exact base.lca_greatest_depth hb a ha hav

theorem lca_image_base (u : Fin k) (v : Fin n) :
    (E).lca (image u) (embed v)=(base.lca (owner u) v).map embed := by
  rw [(E).lca_comm,lca_base_image,base.lca_comm]

end SSSP.Primitives.ForestLeafExpansion
