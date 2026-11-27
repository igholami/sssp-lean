import SSSP.Local.StateGraph
import SSSP.Primitives.TreeForest

/-! Near-edge trees give small native-shell indices and bounded finger windows. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
namespace RadialParams
variable {G : PosGraph} (P : RadialParams G)

theorem nativeShell_at_compAnchor {v : Fin G.n} (hv : 0<P.coord v)
    (hcoord : P.coord v=P.compAnchor v) : P.nativeShell v=0 := by
  apply P.nativeShell_unique hv
  · simpa only [pow_zero,mul_one,hcoord] using le_refl (P.compAnchor v)
  · have ha:=P.compAnchor_pos hv
    have hK:=P.K_real_ge_two
    simp only [Nat.zero_add,pow_one,hcoord]
    nlinarith

theorem nativeShell_bound_from_parent (parent : Fin G.n → Option (Fin G.n))
    (rank : Fin G.n → ℕ)
    (hparent : ∀ v p,parent v=some p → rank p<rank v)
    (hedge : ∀ v p,parent v=some p → ∃ e : Fin G.m,
      P.isNearRadial e=true ∧ G.toMultigraph.EdgeStep v p e)
    (hroot : ∀ v,parent v=none → P.nativeShell v=0) :
    ∀ v,P.nativeShell v≤2*rank v := by
  have aux : ∀ depth,∀ v,rank v=depth → P.nativeShell v≤2*depth := by
    intro depth
    induction depth using Nat.strong_induction_on with
    | h depth ih =>
      intro v hv
      cases hp : parent v with
      | none => rw [hroot v hp];omega
      | some p =>
        obtain ⟨e,he,hstep⟩ := hedge v p hp
        have hs := (P.near_edge_shell_diff_le_two he hstep).1
        have hr := hparent v p hp
        have hb := ih (rank p) (by omega) p rfl
        omega
  intro v
  exact aux (rank v) v rfl

/-- Five boundaries starting two shells below a parent contain every child's
native interval, including the truncated window at shell zero. -/
theorem nativeShell_finger_window {v p : Fin G.n} {e : Fin G.m}
    (he : P.isNearRadial e=true) (hstep : G.toMultigraph.EdgeStep v p e) :
    P.nativeShell p-2≤P.nativeShell v ∧ P.nativeShell v<P.nativeShell p-2+5 := by
  have hh:=P.near_edge_shell_diff_le_two he hstep
  omega

end RadialParams

theorem component_ancestorUp {n : ℕ} (forest : RootedForest n) (component : Fin n → Fin n)
    (hp : ∀ v p,forest.parent v=some p → component p=component v)
    (v : Fin n) (steps : ℕ) : component (forest.ancestorUp v steps)=component v := by
  induction steps generalizing v with
  | zero => rfl
  | succ steps ih =>
    cases h : forest.parent v with
    | none => simp [RootedForest.ancestorUp,h]
    | some p =>
      rw [forest.ancestorUp_parent h,ih p,hp v p h]

theorem component_depth_lt_card {n : ℕ} (forest : RootedForest n) (component : Fin n → Fin n)
    (hp : ∀ v p,forest.parent v=some p → component p=component v) (v : Fin n) :
    forest.depth v<(Finset.univ.filter (fun w : Fin n => component w=component v)).card := by
  classical
  let f : Fin (forest.depth v+1) → Fin n := fun i => forest.ancestorAt v i.val
  have hinj : Function.Injective f := by
    intro i j he
    have hd:=congrArg forest.depth he
    change forest.depth (forest.ancestorAt v i.val)=forest.depth (forest.ancestorAt v j.val) at hd
    rw [forest.depth_ancestorAt (by have hi:=i.isLt;omega),
      forest.depth_ancestorAt (by have hj:=j.isLt;omega)] at hd
    exact Fin.ext hd
  have hs : (Finset.univ.image f)⊆Finset.univ.filter (fun w : Fin n => component w=component v) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact component_ancestorUp forest component hp v (forest.depth v-i.val)
  have hc:=Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hinj] at hc
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  omega

end SSSP.Local
