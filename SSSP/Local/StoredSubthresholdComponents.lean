import SSSP.Primitives.GraphComponentLabels

/-! Actual selected-MST edge filtering and component construction below a
stored block cutoff. Real comparisons are executed on the retained selected
edge weights, and component identifiers come from the implemented union-find. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def readSelectedBelowCutoff (G : Multigraph) (cutoff : ℝ) :
    List (Fin G.m) →Comp (List (Fin G.m))
  | [] =>Comp.pure []
  | e::rest =>Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight =>
      Comp.bind (Comp.realLt weight cutoff) fun below =>
      Comp.bind (Comp.emit .branch below) fun below =>
      Comp.bind (readSelectedBelowCutoff G cutoff rest) fun tail =>
        if below then Comp.bind (Comp.emit .arrayRead e) fun id =>
          Comp.emit .arrayWrite (id::tail)
        else Comp.pure tail

theorem readSelectedBelowCutoff_val (G : Multigraph) (cutoff : ℝ) (selected : List (Fin G.m)) :
    (readSelectedBelowCutoff G cutoff selected).val=selected.filter (fun e =>decide (G.w e<cutoff)) := by
  induction selected with
  | nil =>rfl
  | cons e rest ih =>
    simp only [readSelectedBelowCutoff,Comp.bind_val',Comp.emit_val,Comp.realLt,ih,List.filter_cons]
    by_cases he : G.w e<cutoff <;> simp [he,Comp.bind_val',Comp.emit_val,Comp.pure_val]

theorem readSelectedBelowCutoff_cost (G : Multigraph) (cutoff : ℝ) (selected : List (Fin G.m)) :
    (readSelectedBelowCutoff G cutoff selected).cost≤5*selected.length := by
  induction selected with
  | nil =>rfl
  | cons e rest ih =>
    simp only [readSelectedBelowCutoff,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLt]
    by_cases he : G.w e<cutoff <;>
      simp only [he,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,
        Comp.bind_cost',Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

structure StoredSubthresholdComponents (G : Multigraph) (selected : List (Fin G.m)) (cutoff : ℝ) where
  retained : List (Fin G.m)
  retained_eq : retained=selected.filter (fun e =>decide (G.w e<cutoff))
  components : GraphComponentData G retained

noncomputable def buildStoredSubthresholdComponents (G : Multigraph)
    (selected : List (Fin G.m)) (cutoff : ℝ) :
    Comp (StoredSubthresholdComponents G selected cutoff) :=
  let retained:=readSelectedBelowCutoff G cutoff selected
  let components:=buildGraphComponentData G retained.val
  { val:={retained:=retained.val,retained_eq:=readSelectedBelowCutoff_val G cutoff selected,components:=components.val}
    trace:=retained.trace++components.trace }

theorem StoredSubthresholdComponents.same_iff {G : Multigraph} {selected : List (Fin G.m)} {cutoff : ℝ}
    (out : StoredSubthresholdComponents G selected cutoff) (u v : Fin G.n) :
    out.components.representative u=out.components.representative v ↔
      ReachableIn G (selected.toFinset.filter (fun e =>G.w e<cutoff)) u v := by
  rw [out.components.same_iff,out.retained_eq]
  have he : (selected.filter (fun e =>decide (G.w e<cutoff))).toFinset=
      selected.toFinset.filter (fun e =>G.w e<cutoff) :=by
    ext e
    simp
  rw [he]

theorem buildStoredSubthresholdComponents_cost (G : Multigraph) (hn : 1≤G.n)
    (selected : List (Fin G.m)) (cutoff : ℝ) :
    ((buildStoredSubthresholdComponents G selected cutoff).cost : ℝ)≤
      125*((selected.length : ℝ)+(G.n : ℝ)*tau G.n) := by
  have hr:=readSelectedBelowCutoff_cost G cutoff selected
  have hc:=buildGraphComponentData_cost G hn (readSelectedBelowCutoff G cutoff selected).val
  have hl : (readSelectedBelowCutoff G cutoff selected).val.length≤selected.length :=by
    rw [readSelectedBelowCutoff_val]
    exact List.length_filter_le _ _
  have hrR : ((readSelectedBelowCutoff G cutoff selected).cost : ℝ)≤5*(selected.length : ℝ) :=by exact_mod_cast hr
  have hlR : ((readSelectedBelowCutoff G cutoff selected).val.length : ℝ)≤selected.length :=by exact_mod_cast hl
  have hnR : (0 : ℝ)≤(G.n : ℝ)*tau G.n :=mul_nonneg (Nat.cast_nonneg _) ((by norm_num : (0 : ℝ)≤2).trans (tau_ge_two _))
  unfold buildStoredSubthresholdComponents
  simp only [Comp.cost,List.length_append,Nat.cast_add]
  change ((readSelectedBelowCutoff G cutoff selected).cost : ℝ)+
    ((buildGraphComponentData G (readSelectedBelowCutoff G cutoff selected).val).cost : ℝ)≤_
  nlinarith

end SSSP.Local
