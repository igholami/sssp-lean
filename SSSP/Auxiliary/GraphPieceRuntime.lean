import SSSP.Auxiliary.SharedPieceGrids
import SSSP.Auxiliary.ScaledRadiusCache

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

structure GraphPieceRuntime where
  lower : Fin (auxGraph D cert).n → ℝ
  upper : Fin (auxGraph D cert).n → ℝ
  lower_spec : ∀ v, lower v = auxr D cert v
  upper_spec : ∀ v, upper v = auxR D cert v
  components : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert)
  ranges : PieceRangeData D cert components
  scaled : ScaledRadiusCache lower upper
  grids : SharedPieceGrids components

noncomputable def buildGraphPieceRuntime (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, lower v = auxr D cert v) (hu : ∀ v, upper v = auxR D cert v) :
    Comp (GraphPieceRuntime D cert) :=
  Comp.bind (buildGraphPieceComponents D cert lower upper hl hu) fun components =>
    Comp.bind (buildPieceRanges D cert components lower upper hl hu) fun ranges =>
      Comp.bind (buildScaledRadiusCache lower upper) fun scaled =>
        Comp.bind (buildSharedPieceGrids components ranges) fun grids =>
          Comp.pure ⟨lower,upper,hl,hu,components,ranges,scaled,grids⟩

private theorem bind_cost_real {α β : Type} (c : Comp α) (f : α → Comp β)
    (A B : ℝ) (hc : (c.cost : ℝ) ≤ A) (hf : ∀ a, ((f a).cost : ℝ) ≤ B) :
    ((Comp.bind c f).cost : ℝ) ≤ A + B := by
  rw [Comp.bind_cost',Nat.cast_add]
  exact add_le_add hc (hf c.val)

theorem buildGraphPieceRuntime_cost (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, lower v = auxr D cert v) (hu : ∀ v, upper v = auxR D cert v) :
    ((buildGraphPieceRuntime D cert lower upper hl hu).cost : ℝ) ≤
      350 * (((auxGraph D cert).m : ℝ) + ((auxGraph D cert).n : ℝ) * tau (auxGraph D cert).n) := by
  let n : ℝ := (auxGraph D cert).n
  let work : ℝ := ((auxGraph D cert).m : ℝ) + n * tau (auxGraph D cert).n
  have h : ((buildGraphPieceRuntime D cert lower upper hl hu).cost : ℝ) ≤
      179 * work + (15 * n + ((82 * n + 1) + 152 * n)) := by
    unfold buildGraphPieceRuntime
    apply bind_cost_real _ _ (179 * work) _ (buildGraphPieceComponents_cost D cert lower upper hl hu)
    intro components
    apply bind_cost_real _ _ (15 * n) _ (by dsimp only [n]; exact_mod_cast buildPieceRanges_cost D cert components lower upper hl hu)
    intro ranges
    apply bind_cost_real _ _ (82 * n + 1) _ (by dsimp only [n]; exact_mod_cast buildScaledRadiusCache_cost lower upper)
    intro scaled
    have hg : ((buildSharedPieceGrids components ranges).cost : ℝ) ≤ 152 * n := by
      dsimp only [n]
      exact_mod_cast buildSharedPieceGrids_cost components ranges
    simpa only [Comp.bind_cost',Comp.pure_cost,Nat.cast_add,Nat.cast_zero,add_zero] using hg
  have hn : 1 ≤ n := by dsimp only [n]; exact_mod_cast (auxGraph D cert).n_pos
  have hm : (0 : ℝ) ≤ (auxGraph D cert).m := Nat.cast_nonneg _
  have ht := tau_ge_two (auxGraph D cert).n
  dsimp only [work,n] at h hn ⊢
  nlinarith

end SSSP.Auxiliary
