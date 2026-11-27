import SSSP.Auxiliary.SharedPhysicalPieceGrids
import SSSP.Auxiliary.PieceRangeConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

structure PhysicalGraphPieceRuntime where
 lower : Fin (auxGraph D cert).n → ℝ
 upper : Fin (auxGraph D cert).n → ℝ
 rawLower : Fin (auxGraph D cert).n → ℝ
 rawUpper : Fin (auxGraph D cert).n → ℝ
 lower_spec : ∀v,lower v=auxr D cert v
 upper_spec : ∀v,upper v=auxR D cert v
 rawLower_spec : ∀v,128*rawLower v=auxr D cert v
 rawUpper_spec : ∀v,128*rawUpper v=auxR D cert v
 components : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert)
 ranges : PieceRangeData D cert components
 rawRanges : CompanionPieceRangeData D cert components
 grids : SharedPhysicalPieceGrids components

noncomputable def buildPhysicalGraphPieceRuntime
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v) :
 Comp (PhysicalGraphPieceRuntime D cert) :=
 Comp.bind (buildGraphPieceComponents D cert lower upper hl hu) fun components =>
 Comp.bind (buildPieceRanges D cert components lower upper hl hu) fun ranges =>
 Comp.bind (buildCompanionPieceRanges D cert components rawLower rawUpper hrl hru) fun rawRanges =>
 Comp.bind (buildSharedPhysicalPieceGrids components rawRanges) fun grids =>
 Comp.pure ⟨lower,upper,rawLower,rawUpper,hl,hu,hrl,hru,components,ranges,rawRanges,grids⟩

private theorem bind_cost_real {α β : Type} (c : Comp α) (f : α → Comp β)
 (A B : ℝ) (hc : (c.cost : ℝ)≤A) (hf : ∀a,((f a).cost : ℝ)≤B) :
 ((Comp.bind c f).cost : ℝ)≤A+B := by
 rw [Comp.bind_cost',Nat.cast_add]
 exact add_le_add hc (hf c.val)

theorem buildPhysicalGraphPieceRuntime_cost
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v) :
 ((buildPhysicalGraphPieceRuntime D cert lower upper rawLower rawUpper hl hu hrl hru).cost : ℝ)≤
 300*(((auxGraph D cert).m : ℝ)+(auxGraph D cert).n*tau (auxGraph D cert).n) := by
 let n : ℝ := (auxGraph D cert).n
 let work : ℝ := (auxGraph D cert).m+n*tau (auxGraph D cert).n
 have h : ((buildPhysicalGraphPieceRuntime D cert lower upper rawLower rawUpper hl hu hrl hru).cost : ℝ)≤
   179*work+(15*n+(15*n+152*n)) := by
   unfold buildPhysicalGraphPieceRuntime
   apply bind_cost_real _ _ (179*work) _ (buildGraphPieceComponents_cost D cert lower upper hl hu)
   intro components
   apply bind_cost_real _ _ (15*n) _ (by dsimp only [n]; exact_mod_cast buildPieceRanges_cost D cert components lower upper hl hu)
   intro ranges
   apply bind_cost_real _ _ (15*n) _ (by dsimp only [n]; exact_mod_cast buildCompanionPieceRanges_cost D cert components rawLower rawUpper hrl hru)
   intro rawRanges
   have hg : ((buildSharedPhysicalPieceGrids components rawRanges).cost : ℝ)≤152*n := by
     dsimp only [n]
     exact_mod_cast buildSharedPhysicalPieceGrids_cost components rawRanges
   simpa only [Comp.bind_cost',Comp.pure_cost,Nat.cast_add,Nat.cast_zero,add_zero] using hg
 have hn : (0:ℝ)≤n := Nat.cast_nonneg _
 have hm : (0:ℝ)≤(auxGraph D cert).m := Nat.cast_nonneg _
 have ht := tau_ge_two (auxGraph D cert).n
 dsimp only [n,work] at h hn ⊢
 nlinarith

end SSSP.Auxiliary
