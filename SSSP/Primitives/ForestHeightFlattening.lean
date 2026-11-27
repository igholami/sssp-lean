import SSSP.Primitives.ForestHeightKeep
import SSSP.Primitives.KruskalThresholdStep
import SSSP.Primitives.KeptForestConstruction
import SSSP.Primitives.KeptForestCost
import SSSP.Primitives.KeptForestProperties
import SSSP.Primitives.TerminalForestPruningFlags

/-! Actual equal-height parent-chain suppression. Terminal and root marking,
real comparisons, and reparenting all retain their returned arrays. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Primitives
open scoped Classical

structure HeightFlattenedForest {rawK states : ℕ} (raw : RootedForest rawK)
    (terminal : Fin states→Fin rawK) (height : Fin rawK→ℝ) where
  terminalFlags : Fin rawK→Bool
  terminalFlags_eq : ∀u,terminalFlags u=true ↔ ∃s,terminal s=u
  keep : Fin rawK→Bool
  keep_eq : ∀u,keep u=forestHeightKeep raw.parent terminalFlags height u
  rewired : KeptForest.ComputedKeptForest raw keep

noncomputable def flattenForestHeights {rawK states : ℕ} (raw : RootedForest rawK)
    (terminal : Fin states→Fin rawK) (height : Fin rawK→ℝ) :
    Comp (HeightFlattenedForest raw terminal height) :=
  Comp.bind (TerminalForestPruning.buildTerminalFlags terminal) fun flags=>
  Comp.bind (buildForestHeightKeep raw.parent flags.val height) fun keep=>
  Comp.bind (KeptForest.buildComputedKeptForest raw keep.val) fun rewired=>
    Comp.pure ⟨flags.val,flags.property,keep.val,keep.property,rewired⟩

 theorem flattenForestHeights_cost {rawK states : ℕ} (raw : RootedForest rawK)
    (terminal : Fin states→Fin rawK) (height : Fin rawK→ℝ) :
    (flattenForestHeights raw terminal height).cost≤57*rawK+2*states+1 := by
  have hf := TerminalForestPruning.buildTerminalFlags_cost terminal
  have hk := buildForestHeightKeep_cost raw.parent (TerminalForestPruning.buildTerminalFlags terminal).val.val height
  have hr := KeptForest.buildComputedKeptForest_cost raw
    (buildForestHeightKeep raw.parent (TerminalForestPruning.buildTerminalFlags terminal).val.val height).val.val
  simp only [flattenForestHeights,Comp.bind_cost',Comp.pure_cost]
  omega

namespace HeightFlattenedForest
variable {rawK states : ℕ} {raw : RootedForest rawK}
  {terminal : Fin states→Fin rawK} {height : Fin rawK→ℝ}
  (data : HeightFlattenedForest raw terminal height)

 theorem parent_increasing (hincreasing : ∀u p,raw.parent u=some p→u.val<p.val) :
    ∀u p,data.rewired.forest.parent u=some p→u.val<p.val :=
  data.rewired.parent_increasing hincreasing

 theorem terminal_leaf_preserved (hleaf : ∀s u,raw.parent u≠some (terminal s)) :
    ∀s u,data.rewired.forest.parent u≠some (terminal s) :=
  fun s=>data.rewired.leaf_preserved (terminal s) (hleaf s)

 theorem terminal_kept (s : Fin states) : data.keep (terminal s)=true := by
  rw [data.keep_eq]
  exact forestHeightKeep_terminal raw.parent data.terminalFlags height _
    ((data.terminalFlags_eq _).mpr ⟨s,rfl⟩)

 theorem root_kept (u : Fin rawK) (hu : raw.parent u=none) : data.keep u=true := by
  rw [data.keep_eq]
  exact forestHeightKeep_root raw.parent data.terminalFlags height u hu

 theorem nearest_exists (u : Fin rawK) : ∃v,data.rewired.nearest u=some v := by
  cases he : data.rewired.nearest u with
  | some v=>exact ⟨v,rfl⟩
  | none=>
    have hn : KeptForest.nearestKept raw data.keep u=none := (data.rewired.nearest_eq u).symm.trans he
    exact False.elim (KeptForest.nearestKept_none raw data.keep u hn (raw.rootOf u)
      (data.root_kept _ (raw.parent_rootOf u)) (raw.isAncestor_rootOf u))

 theorem nearest_height (u v : Fin rawK) (huv : data.rewired.nearest u=some v) : height v=height u :=
  nearestKept_height raw data.terminalFlags height data.keep data.keep_eq data.rewired.nearest
    data.rewired.nearest_recurrence u v huv

 theorem nonterminal_parent_height_ne (u p : Fin rawK)
    (ht : data.terminalFlags u=false) (hp : data.rewired.forest.parent u=some p) :
    height u≠height p := by
  have hparent := data.rewired.parent_nearest u
  have hku : data.keep u=true := by
    by_contra hnot
    have hf : data.keep u=false := Bool.eq_false_iff.mpr hnot
    rw [hf] at hparent
    simp only [Bool.false_eq_true,if_false] at hparent
    rw [hparent] at hp
    cases hp
  rw [hku] at hparent
  simp only [if_true] at hparent
  cases hq : raw.parent u with
  | none=>rw [hq] at hparent;simp only [Option.bind_none] at hparent;rw [hparent] at hp;cases hp
  | some q=>
    have hnearest : data.rewired.nearest q=some p := by
      rw [hq] at hparent
      simp only [Option.bind_some] at hparent
      exact hparent.symm.trans hp
    have hclass := data.nearest_height q p hnearest
    have hmark := (data.keep_eq u).symm.trans hku
    have hne : height u≠height q := by
      simpa only [forestHeightKeep,ht,Bool.false_eq_true,if_false,hq,decide_eq_true_eq] using hmark
    exact fun he=>hne (he.trans hclass)

 theorem lca_terminal (s t : Fin states) :
    data.rewired.forest.lca (terminal s) (terminal t)=
      (raw.lca (terminal s) (terminal t)).bind data.rewired.nearest := by
  apply raw.lca_nearestKept data.rewired.forest data.keep data.rewired.nearest
    data.rewired.ancestor
  · intro v a h
    exact KeptForest.nearestKept_some raw data.keep v a ((data.rewired.nearest_eq v).symm.trans h)
  · intro v h
    exact KeptForest.nearestKept_none raw data.keep v ((data.rewired.nearest_eq v).symm.trans h)
  · exact data.terminal_kept s
  · exact data.terminal_kept t

 theorem sameComponent (s t : Fin states) :
    data.rewired.forest.sameComponent (terminal s) (terminal t) ↔ raw.sameComponent (terminal s) (terminal t) := by
  constructor
  · intro hsame
    by_contra hnot
    have hnone := (raw.lca_eq_none_iff _ _).mpr hnot
    have hflat : data.rewired.forest.lca (terminal s) (terminal t)=none := by rw [data.lca_terminal,hnone];rfl
    exact (data.rewired.forest.lca_eq_none_iff _ _).mp hflat hsame
  · intro hsame
    by_contra hnot
    have hnone := (data.rewired.forest.lca_eq_none_iff _ _).mpr hnot
    cases hr : raw.lca (terminal s) (terminal t) with
    | none=>exact (raw.lca_eq_none_iff _ _).mp hr hsame
    | some C=>
      obtain ⟨R,hR⟩ := data.nearest_exists C
      rw [data.lca_terminal,hr] at hnone
      simp only [Option.bind_some,hR] at hnone
      cases hnone

 theorem lca_height (s t : Fin states) (C : Fin rawK) (hC : raw.lca (terminal s) (terminal t)=some C) :
    ∃R,data.rewired.forest.lca (terminal s) (terminal t)=some R ∧ height R=height C := by
  obtain ⟨R,hR⟩ := data.nearest_exists C
  exact ⟨R,by rw [data.lca_terminal,hC];exact hR,data.nearest_height C R hR⟩

 theorem bottleneck (s t : Fin states) :
    forestBottleneckValue data.rewired.forest height terminal s t =
      forestBottleneckValue raw height terminal s t := by
  unfold forestBottleneckValue
  cases he : raw.lca (terminal s) (terminal t) with
  | none => rw [data.lca_terminal,he];rfl
  | some C =>
    obtain ⟨R,hR,hheight⟩ := data.lca_height s t C he
    rw [hR]
    exact congrArg (fun x : ℝ => (x : WithTop ℝ)) hheight

end HeightFlattenedForest
end SSSP.Primitives
