import SSSP.Primitives.TreeForest
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.KeptForest
open scoped Classical
variable {rawK : ℕ} (F : RootedForest rawK) (keep : Fin rawK→Bool)

def advanceDescriptor (v : Fin rawK) (selected : Bool) (inherited : Option (Fin rawK×ℕ)) :
    Option (Fin rawK×ℕ) :=
  if selected then some (v,((inherited.map (fun entry=>entry.2+1)).getD 0)) else inherited

/-- Proof-level specification of the descriptor propagated by the actual
root-to-leaf pass. Its depth counts retained ancestors, rather than raw edges. -/
noncomputable def nearestDescriptor (v : Fin rawK) : Option (Fin rawK×ℕ) :=
  advanceDescriptor v (keep v) (match hp : F.parent v with
    | none=>none
    | some p=>nearestDescriptor p)
termination_by F.depth v
decreasing_by have hd:=F.depth_parent v p hp;omega

noncomputable def parentDescriptor (v : Fin rawK) : Option (Fin rawK×ℕ) :=
  (F.parent v).bind (nearestDescriptor F keep)

noncomputable def nearestKept (v : Fin rawK) : Option (Fin rawK) :=
  (nearestDescriptor F keep v).map Prod.fst

theorem nearestDescriptor_eq (v : Fin rawK) :
    nearestDescriptor F keep v=advanceDescriptor v (keep v) (parentDescriptor F keep v) := by
  rw [nearestDescriptor]
  unfold parentDescriptor
  cases F.parent v <;> rfl

theorem nearestDescriptor_valid (v p : Fin rawK) (d : ℕ)
    (h : nearestDescriptor F keep v=some (p,d)) :
    keep p=true ∧ nearestDescriptor F keep p=some (p,d) ∧ F.IsAncestor p v := by
  have original:=h
  rw [nearestDescriptor_eq] at h
  by_cases hv : keep v=true
  · simp only [advanceDescriptor,hv,↓reduceIte] at h
    have he:=congrArg Prod.fst (Option.some.inj h)
    change v=p at he
    subst p
    exact ⟨hv,original,F.isAncestor_refl v⟩
  · have hvf : keep v=false:=by cases hk:keep v <;> simp_all
    simp only [advanceDescriptor,hvf,Bool.false_eq_true,↓reduceIte] at h
    unfold parentDescriptor at h
    cases hp : F.parent v with
    | none=>simp only [hp,Option.bind_none] at h;cases h
    | some q=>
        have hq : nearestDescriptor F keep q=some (p,d) := by simpa only [hp,Option.bind_some] using h
        have ih:=nearestDescriptor_valid q p d hq
        exact ⟨ih.1,ih.2.1,F.isAncestor_trans ih.2.2 (F.isAncestor_parent hp)⟩
termination_by F.depth v
decreasing_by have hd:=F.depth_parent v q hp;omega

theorem parentDescriptor_valid (v p : Fin rawK) (d : ℕ)
    (h : parentDescriptor F keep v=some (p,d)) :
    keep p=true ∧ nearestDescriptor F keep p=some (p,d) ∧
      F.IsAncestor p v ∧ F.depth p<F.depth v := by
  unfold parentDescriptor at h
  cases hp : F.parent v with
  | none=>simp only [hp,Option.bind_none] at h;cases h
  | some q=>
      have hq : nearestDescriptor F keep q=some (p,d) := by simpa only [hp,Option.bind_some] using h
      have hh:=nearestDescriptor_valid F keep q p d hq
      have hd:=F.depth_parent v q hp
      exact ⟨hh.1,hh.2.1,F.isAncestor_trans hh.2.2 (F.isAncestor_parent hp),by have ha:=hh.2.2.1;omega⟩

theorem nearestKept_self (v : Fin rawK) (hv : keep v=true) : nearestKept F keep v=some v := by
  simp only [nearestKept,nearestDescriptor_eq,advanceDescriptor,hv,↓reduceIte,Option.map_some]

theorem nearestKept_eq (v : Fin rawK) :
    nearestKept F keep v=(if keep v then some v else (F.parent v).bind (nearestKept F keep)) := by
  unfold nearestKept
  rw [nearestDescriptor_eq]
  cases hv : keep v with
  | true=>simp only [advanceDescriptor,hv,↓reduceIte,Option.map_some]
  | false=>
      simp only [advanceDescriptor,hv,Bool.false_eq_true,↓reduceIte]
      unfold parentDescriptor
      cases F.parent v <;> rfl

theorem nearestKept_some (v a : Fin rawK) (h : nearestKept F keep v=some a) :
    keep a=true ∧ F.IsAncestor a v ∧
      ∀b,keep b=true→F.IsAncestor b v→F.IsAncestor b a := by
  rw [nearestKept_eq] at h
  by_cases hv : keep v=true
  · simp only [hv,↓reduceIte,Option.some.injEq] at h
    subst a
    exact ⟨hv,F.isAncestor_refl v,fun _ _ hb=>hb⟩
  · have hvf : keep v=false:=by cases hh:keep v <;> simp_all
    simp only [hvf,Bool.false_eq_true,↓reduceIte] at h
    cases hp : F.parent v with
    | none=>simp only [hp,Option.bind_none] at h;cases h
    | some q=>
        have hq : nearestKept F keep q=some a :=by simpa only [hp,Option.bind_some] using h
        have ih:=nearestKept_some q a hq
        refine ⟨ih.1,F.isAncestor_trans ih.2.1 (F.isAncestor_parent hp),?_⟩
        intro b hb ha
        have hne : b≠v:=by intro he;exact hv (he ▸ hb)
        exact ih.2.2 b hb (F.isAncestor_of_parent_ne hp ha hne)
termination_by F.depth v
decreasing_by have hd:=F.depth_parent v q hp;omega

theorem nearestKept_none (v : Fin rawK) (h : nearestKept F keep v=none) :
    ∀b,keep b=true→¬F.IsAncestor b v := by
  rw [nearestKept_eq] at h
  by_cases hv : keep v=true
  · simp only [hv,↓reduceIte,Option.some_ne_none] at h
  · have hvf : keep v=false:=by cases hh:keep v <;> simp_all
    simp only [hvf,Bool.false_eq_true,↓reduceIte] at h
    cases hp : F.parent v with
    | none=>
        intro b hb ha
        have hroot:=F.depth_root v hp
        have he : b=v:=F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) (by have hh:=ha.1;omega)
        exact hv (he ▸ hb)
    | some q=>
        have hq : nearestKept F keep q=none :=by simpa only [hp,Option.bind_some] using h
        intro b hb ha
        have hne : b≠v:=by intro he;exact hv (he ▸ hb)
        exact nearestKept_none q hq b hb (F.isAncestor_of_parent_ne hp ha hne)
termination_by F.depth v
decreasing_by have hd:=F.depth_parent v q hp;omega

noncomputable def rewiredParent (v : Fin rawK) : Option (Fin rawK) :=
  if keep v then (parentDescriptor F keep v).map Prod.fst else none
noncomputable def rewiredDepth (v : Fin rawK) : ℕ :=
  if keep v then ((nearestDescriptor F keep v).map Prod.snd).getD 0 else 0

theorem rewired_depth_root (v : Fin rawK) (hp : rewiredParent F keep v=none) :
    rewiredDepth F keep v=0 := by
  by_cases hv : keep v=true
  · cases hd : parentDescriptor F keep v with
    | none=>simp only [rewiredDepth,hv,↓reduceIte,nearestDescriptor_eq,advanceDescriptor,hd,
        Option.map_none,Option.getD_none,Option.map_some,Option.getD_some]
    | some entry=>simp only [rewiredParent,hv,↓reduceIte,hd,Option.map_some,Option.some_ne_none] at hp
  · have hvf : keep v=false:=by cases hh:keep v <;> simp_all
    simp only [rewiredDepth,hvf,Bool.false_eq_true,↓reduceIte]

theorem rewired_depth_parent (v p : Fin rawK) (hp : rewiredParent F keep v=some p) :
    rewiredDepth F keep v=rewiredDepth F keep p+1 := by
  have hv : keep v=true := by
    by_contra hn
    have hf : keep v=false:=by cases hh:keep v <;> simp_all
    simp only [rewiredParent,hf,Bool.false_eq_true,↓reduceIte] at hp
    cases hp
  cases hd : parentDescriptor F keep v with
  | none=>
      simp only [rewiredParent,hv,↓reduceIte,hd,Option.map_none] at hp
      cases hp
  | some entry=>
      rcases entry with ⟨q,d⟩
      have he : q=p := by simpa only [rewiredParent,hv,↓reduceIte,hd,Option.map_some,Option.some.injEq] using hp
      subst q
      have hvalid:=parentDescriptor_valid F keep v p d hd
      have hdesc : nearestDescriptor F keep v=some (v,d+1) := by
        rw [nearestDescriptor_eq,hd]
        simp only [advanceDescriptor,hv,↓reduceIte,Option.map_some,Option.getD_some]
      simp only [rewiredDepth,hv,hvalid.1,↓reduceIte,hdesc,hvalid.2.1,Option.map_some,Option.getD_some]

theorem rewiredParent_spec (v p : Fin rawK) (hp : rewiredParent F keep v=some p) :
    keep v=true ∧ keep p=true ∧ F.IsAncestor p v ∧ F.depth p<F.depth v := by
  have hv : keep v=true := by
    by_contra hn
    have hf : keep v=false:=by cases hh:keep v <;> simp_all
    simp only [rewiredParent,hf,Bool.false_eq_true,↓reduceIte] at hp
    cases hp
  cases hd : parentDescriptor F keep v with
  | none=>simp only [rewiredParent,hv,↓reduceIte,hd,Option.map_none] at hp;cases hp
  | some entry=>
      rcases entry with ⟨q,d⟩
      have he : q=p :=by simpa only [rewiredParent,hv,↓reduceIte,hd,Option.map_some,Option.some.injEq] using hp
      subst q
      have hh:=parentDescriptor_valid F keep v p d hd
      exact ⟨hv,hh.1,hh.2.2.1,hh.2.2.2⟩

noncomputable def semanticForest : RootedForest rawK where
  parent:=rewiredParent F keep
  depth:=rewiredDepth F keep
  depth_root:=rewired_depth_root F keep
  depth_parent:=rewired_depth_parent F keep
theorem semanticForest_ancestor (a v : Fin rawK) (hv : keep v=true) :
    (semanticForest F keep).IsAncestor a v ↔ F.IsAncestor a v ∧ keep a=true := by
  constructor
  · intro ha
    by_cases he : a=v
    · subst a;exact ⟨F.isAncestor_refl v,hv⟩
    · cases hp : (semanticForest F keep).parent v with
      | none=>
          have hz:=(semanticForest F keep).depth_root v hp
          have heq : a=v :=(semanticForest F keep).isAncestor_of_eq_depth ha
            ((semanticForest F keep).isAncestor_refl v) (by have hh:=ha.1;omega)
          exact False.elim (he heq)
      | some p=>
          have hparent:=rewiredParent_spec F keep v p hp
          have hap:=(semanticForest F keep).isAncestor_of_parent_ne hp ha he
          have ih:=(semanticForest_ancestor a p hparent.2.1).mp hap
          exact ⟨F.isAncestor_trans ih.1 hparent.2.2.1,ih.2⟩
  · rintro ⟨ha,hka⟩
    by_cases he : a=v
    · subst a;exact (semanticForest F keep).isAncestor_refl v
    · cases hp : F.parent v with
      | none=>
          have hz:=F.depth_root v hp
          have heq : a=v:=F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) (by have hh:=ha.1;omega)
          exact False.elim (he heq)
      | some q=>
          have haq:=F.isAncestor_of_parent_ne hp ha he
          cases hn : nearestKept F keep q with
          | none=>exact False.elim (nearestKept_none F keep q hn a hka haq)
          | some p=>
              have hnear:=nearestKept_some F keep q p hn
              have hpa:=hnear.2.2 a hka haq
              have hsparent : (semanticForest F keep).parent v=some p := by
                change rewiredParent F keep v=some p
                simp only [rewiredParent,hv,↓reduceIte,parentDescriptor,hp,Option.bind_some]
                exact hn
              have hpInfo:=rewiredParent_spec F keep v p hsparent
              have ih:=(semanticForest_ancestor a p hnear.1).mpr ⟨hpa,hka⟩
              exact (semanticForest F keep).isAncestor_trans ih
                ((semanticForest F keep).isAncestor_parent hsparent)
termination_by F.depth v
decreasing_by
  all_goals first | exact hparent.2.2.2 | exact hpInfo.2.2.2
end SSSP.Primitives.KeptForest
