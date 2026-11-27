import SSSP.Primitives.TerminalForestPruningPacking
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives.TerminalForestPruning
open scoped Classical

theorem ancestor_comparable {rawK : ℕ} (F : RootedForest rawK) (a b v : Fin rawK)
    (ha : F.IsAncestor a v) (hb : F.IsAncestor b v) (hd : F.depth a≤F.depth b) : F.IsAncestor a b := by
  refine ⟨hd,?_⟩
  rw [←hb.2,F.ancestorAt_ancestorAt hd hb.1]
  exact ha.2

theorem lca_of_distinct_children {rawK : ℕ} (F : RootedForest rawK)
    (v cx cy x y : Fin rawK) (hcx : F.parent cx=some v) (hcy : F.parent cy=some v)
    (hne : cx≠cy) (hx : F.IsAncestor cx x) (hy : F.IsAncestor cy y) : F.lca x y=some v := by
  apply F.lca_unique (F.isAncestor_trans (F.isAncestor_parent hcx) hx)
    (F.isAncestor_trans (F.isAncestor_parent hcy) hy)
  intro a hax hay
  by_contra hnot
  have hda : F.depth v<F.depth a:=by omega
  have hdx:=F.depth_parent cx v hcx
  have hdy:=F.depth_parent cy v hcy
  have hcxa:=ancestor_comparable F cx a x hx hax (by omega)
  have hcya:=ancestor_comparable F cy a y hy hay (by omega)
  exact hne (F.isAncestor_of_eq_depth hcxa hcya (by omega))

private theorem two_members {α : Type} (xs : List α) (x y : α)
    (hx : x∈xs) (hy : y∈xs) (hne : x≠y) : 2≤xs.length := by
  cases xs with
  | nil=>cases hx
  | cons a rest=>
      cases rest with
      | nil=>
          simp only [List.mem_singleton] at hx hy
          exact False.elim (hne (hx.trans hy.symm))
      | cons b rest=>simp

theorem lca_children_count {rawK : ℕ} (F : RootedForest rawK) (x y v : Fin rawK)
    (hlca : F.lca x y=some v) (hx : x≠v) (hy : y≠v) : 2≤(children F v).length := by
  have hc:=F.lca_is_common_ancestor hlca
  obtain ⟨cx,hcx,hax⟩:=descendant_child F v x hc.1 hx
  obtain ⟨cy,hcy,hay⟩:=descendant_child F v y hc.2 hy
  have hne : cx≠cy := by
    intro he
    have hm:=F.lca_greatest_depth hlca cx hax (he.symm ▸ hay)
    have hd:=F.depth_parent cx v hcx
    omega
  exact two_members _ cx cy ((mem_children_iff F v cx).mpr hcx)
    ((mem_children_iff F v cy).mpr hcy) hne

namespace RetainedPacking
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
  (data : RetainedPacking F terminal)

/-- A retained nonterminal is the exact raw LCA of two actual terminal IDs. -/
theorem nonterminal_witness (i : Fin data.size) (hnative : ∀s,data.terminalLeaf s≠i) :
    ∃s t,F.lca (terminal s) (terminal t)=some (data.embed i) := by
  let v:=data.embed i
  have hr : keepFlag F data.marks.terminalFlags v=true :=
    (data.marks.retained_eq v).symm.trans (data.embed_retained i)
  have ht : data.marks.terminalFlags v=false := by
    cases hh : data.marks.terminalFlags v with
    | false=>rfl
    | true=>
        obtain ⟨s,hs⟩:=(data.marks.terminalFlags_eq v).mp hh
        have he : data.terminalLeaf s=i:=data.embed_injective ((data.embed_terminalLeaf s).trans hs)
        exact False.elim (hnative s he)
  have hcount : 2≤liveChildCount F data.marks.terminalFlags v := by
    simp only [keepFlag,ht,Bool.false_or] at hr
    exact of_decide_eq_true hr
  let selected:=(children F v).filter (liveFlag F data.marks.terminalFlags)
  have hnd : selected.Nodup:=(children_nodup F v).filter _
  have hcard : 1<selected.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd]
    exact Nat.lt_of_succ_le hcount
  obtain ⟨cx,hcx,cy,hcy,hne⟩:=Finset.one_lt_card.mp hcard
  have hx:=List.mem_filter.mp (List.mem_toFinset.mp hcx)
  have hy:=List.mem_filter.mp (List.mem_toFinset.mp hcy)
  obtain ⟨x,hxTerminal,hax⟩:=of_decide_eq_true hx.2
  obtain ⟨y,hyTerminal,hay⟩:=of_decide_eq_true hy.2
  obtain ⟨s,hs⟩:=(data.marks.terminalFlags_eq x).mp hxTerminal
  obtain ⟨t,ht⟩:=(data.marks.terminalFlags_eq y).mp hyTerminal
  refine ⟨s,t,?_⟩
  rw [hs,ht]
  exact lca_of_distinct_children F v cx cy x y ((mem_children_iff F v cx).mp hx.1)
    ((mem_children_iff F v cy).mp hy.1) hne hax hay
end RetainedPacking
end SSSP.Primitives.TerminalForestPruning
