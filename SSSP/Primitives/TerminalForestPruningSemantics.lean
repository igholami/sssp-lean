import SSSP.Primitives.TerminalForestPruningFlags
import SSSP.Primitives.EulerTourConstruction
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical
variable {rawK : ℕ} (F : RootedForest rawK) (terminal : Fin rawK→Bool)

/-- Proof-level liveness specification for the actual bottom-up word pass. -/
def HasTerminalBelow (v : Fin rawK) : Prop :=
  ∃t,terminal t=true ∧ F.IsAncestor v t

noncomputable def liveFlag (v : Fin rawK) : Bool := decide (HasTerminalBelow F terminal v)
noncomputable def liveChildCount (v : Fin rawK) : ℕ :=
  ((children F v).filter (liveFlag F terminal)).length
noncomputable def keepFlag (v : Fin rawK) : Bool :=
  terminal v || decide (2≤liveChildCount F terminal v)

theorem descendant_child (v p : Fin rawK) (ha : F.IsAncestor v p) (hne : p≠v) :
    ∃c,F.parent c=some v ∧ F.IsAncestor c p := by
  have hlt : F.depth v<F.depth p := by
    rcases lt_or_eq_of_le ha.1 with h|h
    · exact h
    · apply False.elim
      apply hne
      have hh:=ha.2
      rw [h,F.ancestorAt_depth] at hh
      exact hh
  let c:=F.ancestorAt p (F.depth v+1)
  have hc : F.IsAncestor c p:=F.isAncestor_ancestorAt (by omega)
  have hd : F.depth c=F.depth v+1:=F.depth_ancestorAt (by omega)
  refine ⟨c,?_,hc⟩
  cases hp : F.parent c with
  | none=>have hh:=F.depth_root c hp;omega
  | some parent=>
      have hpd:=F.depth_parent c parent hp
      have hpa:=F.isAncestor_trans (F.isAncestor_parent hp) hc
      have he : parent=v:=F.isAncestor_of_eq_depth hpa ha (by omega)
      exact congrArg some he

theorem hasTerminalBelow_iff (v : Fin rawK) :
    HasTerminalBelow F terminal v ↔
      terminal v=true ∨ ∃c∈children F v,HasTerminalBelow F terminal c := by
  constructor
  · rintro ⟨t,ht,ha⟩
    by_cases he : t=v
    · exact Or.inl (he ▸ ht)
    · obtain ⟨c,hp,hc⟩:=descendant_child F v t ha he
      exact Or.inr ⟨c,(mem_children_iff F v c).mpr hp,t,ht,hc⟩
  · rintro (ht|⟨c,hc,t,ht,ha⟩)
    · exact ⟨v,ht,F.isAncestor_refl v⟩
    · exact ⟨t,ht,F.isAncestor_trans
        (F.isAncestor_parent ((mem_children_iff F v c).mp hc)) ha⟩

theorem liveChildCount_pos_iff (v : Fin rawK) :
    0<liveChildCount F terminal v ↔ ∃c∈children F v,HasTerminalBelow F terminal c := by
  unfold liveChildCount
  constructor
  · intro hp
    obtain ⟨c,hc⟩:=List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hp)
    have hm:=List.mem_filter.mp hc
    exact ⟨c,hm.1,of_decide_eq_true hm.2⟩
  · rintro ⟨c,hc,ht⟩
    apply List.length_pos_iff.mpr
    intro he
    have hm : c∈(children F v).filter (liveFlag F terminal) :=
      List.mem_filter.mpr ⟨hc,decide_eq_true ht⟩
    rw [he] at hm
    cases hm

theorem liveFlag_eq (v : Fin rawK) :
    liveFlag F terminal v=(terminal v || decide (0<liveChildCount F terminal v)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true]
  change (decide (HasTerminalBelow F terminal v)=true) ↔ _
  constructor
  · intro h
    rcases (hasTerminalBelow_iff F terminal v).mp (of_decide_eq_true h) with h|h
    · exact Or.inl h
    · exact Or.inr (decide_eq_true ((liveChildCount_pos_iff F terminal v).mpr h))
  · rintro (h|h)
    · exact decide_eq_true ((hasTerminalBelow_iff F terminal v).mpr (Or.inl h))
    · exact decide_eq_true ((hasTerminalBelow_iff F terminal v).mpr
        (Or.inr ((liveChildCount_pos_iff F terminal v).mp (of_decide_eq_true h))))

theorem terminal_kept (v : Fin rawK) (ht : terminal v=true) : keepFlag F terminal v=true := by
  simp only [keepFlag,ht,Bool.true_or]

theorem terminal_ancestor_eq (leaf : ∀t,terminal t=true→∀c,F.parent c≠some t)
    (v t : Fin rawK) (hv : terminal v=true) (ha : F.IsAncestor v t) : t=v := by
  by_contra hne
  obtain ⟨c,hc,_⟩:=descendant_child F v t ha hne
  exact leaf v hv c hc
private theorem two_le_length_of_distinct_members {α : Type} (xs : List α) (x y : α)
    (hx : x∈xs) (hy : y∈xs) (hne : x≠y) : 2≤xs.length := by
  cases xs with
  | nil=>cases hx
  | cons a rest=>
      cases rest with
      | nil=>
          simp only [List.mem_singleton] at hx hy
          exact False.elim (hne (hx.trans hy.symm))
      | cons b rest=>simp

/-- Every raw LCA of two terminals survives suppression. Consequently the
later dense embedding can preserve exact raw LCA identifiers, not only LCA
heights or terminal connectivity. -/
theorem terminal_lca_kept (x y z : Fin rawK) (hx : terminal x=true) (hy : terminal y=true)
    (hz : F.lca x y=some z) : keepFlag F terminal z=true := by
  by_cases ht : terminal z=true
  · exact terminal_kept F terminal z ht
  · have hcommon:=F.lca_is_common_ancestor hz
    have hxn : x≠z := by intro he;exact ht (he ▸ hx)
    have hyn : y≠z := by intro he;exact ht (he ▸ hy)
    obtain ⟨cx,hcx,hax⟩:=descendant_child F z x hcommon.1 hxn
    obtain ⟨cy,hcy,hay⟩:=descendant_child F z y hcommon.2 hyn
    have hne : cx≠cy := by
      intro he
      have hmax:=F.lca_greatest_depth hz cx hax (he.symm ▸ hay)
      have hd:=F.depth_parent cx z hcx
      omega
    have hxm : cx∈(children F z).filter (liveFlag F terminal) :=
      List.mem_filter.mpr ⟨(mem_children_iff F z cx).mpr hcx,decide_eq_true ⟨x,hx,hax⟩⟩
    have hym : cy∈(children F z).filter (liveFlag F terminal) :=
      List.mem_filter.mpr ⟨(mem_children_iff F z cy).mpr hcy,decide_eq_true ⟨y,hy,hay⟩⟩
    have hcount : 2≤liveChildCount F terminal z:=
      two_le_length_of_distinct_members _ cx cy hxm hym hne
    rw [keepFlag,show decide (2≤liveChildCount F terminal z)=true from decide_eq_true hcount,Bool.or_true]
end SSSP.Primitives.TerminalForestPruning
