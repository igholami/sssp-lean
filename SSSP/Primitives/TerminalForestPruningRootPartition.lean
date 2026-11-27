import SSSP.Primitives.TerminalForestPruningRoots
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning
open scoped Classical

theorem root_subtree_sum {rawK : ℕ} (F : RootedForest rawK)
    (roots : List {v : Fin rawK // F.parent v=none})
    (hn : (roots.map Subtype.val).Nodup)
    (complete : ∀v,F.parent v=none→v∈roots.map Subtype.val) :
    (roots.map (fun r=>subtreeSize F r.val)).sum=rawK := by
  let R:=(roots.map Subtype.val).toFinset
  have hparent : ∀r∈R,F.parent r=none := by
    intro r hr
    obtain ⟨root,hroot,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hr)
    exact he ▸ root.property
  have hdisj : Set.PairwiseDisjoint (R : Set (Fin rawK)) (descSet F) := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hax : F.IsAncestor a x :=by simpa only [descSet,Finset.mem_filter,Finset.mem_univ,true_and] using hx
    have hbx : F.IsAncestor b x :=by simpa only [descSet,Finset.mem_filter,Finset.mem_univ,true_and] using hy
    have hda:=F.depth_root a (hparent a ha)
    have hdb:=F.depth_root b (hparent b hb)
    exact hne (F.isAncestor_of_eq_depth hax hbx (by omega))
  have hcover : R.biUnion (descSet F)=Finset.univ := by
    ext x
    constructor
    · intro _;exact Finset.mem_univ _
    · intro _
      refine Finset.mem_biUnion.mpr ⟨F.rootOf x,List.mem_toFinset.mpr (complete _ (F.parent_rootOf x)),?_⟩
      simpa only [descSet,Finset.mem_filter,Finset.mem_univ,true_and] using F.isAncestor_rootOf x
  calc
    (roots.map (fun r=>subtreeSize F r.val)).sum=
      ((roots.map Subtype.val).map (subtreeSize F)).sum := by rw [List.map_map];rfl
    _=∑r∈R,subtreeSize F r := (List.sum_toFinset _ hn).symm
    _=∑r∈R,(descSet F r).card := Finset.sum_congr rfl (fun r _=>subtreeSize_eq_card_descSet F r)
    _=(R.biUnion (descSet F)).card := (Finset.card_biUnion hdisj).symm
    _=rawK :=by rw [hcover,Finset.card_univ,Fintype.card_fin]
end SSSP.Primitives.TerminalForestPruning
