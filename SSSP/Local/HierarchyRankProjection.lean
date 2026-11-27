import SSSP.Primitives.TreeQueries

/-! Actual projection of retained state arcs onto root pairs or splitting
children. These records are the source of hierarchy root/child rank DAGs. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

structure HierarchyRankRecord (m k : ℕ) where
  group : Option (Fin k)
  source : Fin k
  target : Fin k
  origin : Fin m

noncomputable def querySplittingChildren {k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (C source target : Fin k) : Comp (Option (Fin k × Fin k)) :=
  let depth := Comp.emit .arrayRead (F.depth C)
  let level := Comp.emit .wordAdd (depth.val+1)
  let sourceDepth := Comp.emit .arrayRead (F.depth source)
  let targetDepth := Comp.emit .arrayRead (F.depth target)
  let left := Comp.emit .wordCmp (decide (level.val≤sourceDepth.val))
  let right := Comp.emit .wordCmp (decide (level.val≤targetDepth.val))
  let both := Comp.emit .wordBit (left.val&&right.val)
  let branch := Comp.emit .branch both.val
  let result := if h : branch.val=true then
      let hl : level.val≤F.depth source := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
      let hr : level.val≤F.depth target := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
      let l := queries.queryLA source level.val hl
      let r := queries.queryLA target level.val hr
      (⟨some (l.val,r.val),l.trace++r.trace⟩ : Comp (Option (Fin k × Fin k)))
    else Comp.pure none
  ⟨result.val,depth.trace++level.trace++sourceDepth.trace++targetDepth.trace++left.trace++right.trace++both.trace++branch.trace++result.trace⟩

 theorem querySplittingChildren_val {k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (C source target : Fin k) :
    (querySplittingChildren F queries C source target).val=
      if F.depth C+1≤F.depth source ∧ F.depth C+1≤F.depth target then
        some (F.ancestorAt source (F.depth C+1),F.ancestorAt target (F.depth C+1)) else none := by
  unfold querySplittingChildren
  simp only [Comp.emit_val]
  by_cases hl : F.depth C+1≤F.depth source <;> by_cases hr : F.depth C+1≤F.depth target <;>
    simp [hl,hr,TreeQueryIndex.queryLA_val,Comp.pure_val]

 theorem querySplittingChildren_cost {k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (C source target : Fin k) : (querySplittingChildren F queries C source target).cost≤30*treeQueryOverhead+8 := by
  unfold querySplittingChildren
  dsimp only
  split_ifs with h
  · have hl : F.depth C+1≤F.depth source := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
    have hr : F.depth C+1≤F.depth target := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    have hleft := queries.queryLA_cost_le source (F.depth C+1) hl
    have hright := queries.queryLA_cost_le target (F.depth C+1) hr
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil] at *
    omega
  · simp [Comp.cost,Comp.emit,Comp.pure]

noncomputable def projectHierarchyRankArc {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (height : Fin k → ℝ) (leaf : Fin states → Fin k)
    (src dst : Fin m → Fin states) (weight : Fin m → ℝ) (e : Fin m) : Comp (Option (HierarchyRankRecord m k)) :=
  Comp.bind (Comp.emit .arrayRead (src e)) fun sourceState =>
  Comp.bind (Comp.emit .arrayRead (dst e)) fun targetState =>
  Comp.bind (Comp.emit .arrayRead (leaf sourceState)) fun source =>
  Comp.bind (Comp.emit .arrayRead (leaf targetState)) fun target =>
  Comp.bind (Comp.emit .arrayRead (weight e)) fun length =>
  Comp.bind (queries.queryLCA source target) fun lca =>
  Comp.bind (Comp.emit .branch lca) fun lca => match lca with
    | none => Comp.bind (queries.queryLA source 0 (Nat.zero_le _)) fun sourceRoot =>
        Comp.bind (queries.queryLA target 0 (Nat.zero_le _)) fun targetRoot =>
          Comp.emit .arrayWrite (some ⟨none,sourceRoot,targetRoot,e⟩)
    | some C => Comp.bind (Comp.emit .arrayRead (height C)) fun level =>
        Comp.bind (Comp.realLt length level) fun light =>
        Comp.bind (Comp.emit .branch light) fun light =>
          if light then Comp.bind (querySplittingChildren F queries C source target) fun children =>
            Comp.bind (Comp.emit .branch children) fun children => match children with
              | none => Comp.pure none
              | some (a,b) => Comp.bind (Comp.emit .wordCmp (decide (a≠b))) fun distinct =>
                  Comp.bind (Comp.emit .branch distinct) fun distinct =>
                    if distinct then Comp.emit .arrayWrite (some ⟨some C,a,b,e⟩) else Comp.pure none
          else Comp.pure none

noncomputable def hierarchyRankProjectionSpec {m states k : ℕ} (F : RootedForest k)
    (height : Fin k → ℝ) (leaf : Fin states → Fin k)
    (src dst : Fin m → Fin states) (weight : Fin m → ℝ) (e : Fin m) : Option (HierarchyRankRecord m k) :=
  let source := leaf (src e)
  let target := leaf (dst e)
  match F.lca source target with
  | none => some ⟨none,F.rootOf source,F.rootOf target,e⟩
  | some C => if weight e<height C then
      if F.depth C+1≤F.depth source ∧ F.depth C+1≤F.depth target then
        let a := F.ancestorAt source (F.depth C+1)
        let b := F.ancestorAt target (F.depth C+1)
        if a≠b then some ⟨some C,a,b,e⟩ else none
      else none
    else none

 theorem projectHierarchyRankArc_val {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (height : Fin k → ℝ) (leaf : Fin states → Fin k)
    (src dst : Fin m → Fin states) (weight : Fin m → ℝ) (e : Fin m) :
    (projectHierarchyRankArc F queries height leaf src dst weight e).val=
      hierarchyRankProjectionSpec F height leaf src dst weight e := by
  simp only [projectHierarchyRankArc,Comp.bind_val',Comp.emit_val,TreeQueryIndex.queryLCA_val,
    TreeQueryIndex.queryLA_val,querySplittingChildren_val,Comp.realLt,hierarchyRankProjectionSpec]
  cases h : F.lca (leaf (src e)) (leaf (dst e)) with
  | none => simp [Comp.bind_val',Comp.emit_val,TreeQueryIndex.queryLA_val,RootedForest.rootOf]
  | some C =>
    by_cases hl : weight e<height C <;>
      by_cases hb : F.depth C<F.depth (leaf (src e)) ∧ F.depth C<F.depth (leaf (dst e)) <;>
      by_cases he : F.ancestorAt (leaf (src e)) (F.depth C+1)=F.ancestorAt (leaf (dst e)) (F.depth C+1) <;>
      simp [hl,hb,he,Comp.bind_val',Comp.emit_val,Comp.pure_val,querySplittingChildren_val,TreeQueryIndex.queryLA_val]

 theorem projectHierarchyRankArc_cost {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
    (height : Fin k → ℝ) (leaf : Fin states → Fin k)
    (src dst : Fin m → Fin states) (weight : Fin m → ℝ) (e : Fin m) :
    (projectHierarchyRankArc F queries height leaf src dst weight e).cost≤50*treeQueryOverhead+25 := by
  have hlca := queries.queryLCA_cost_le (leaf (src e)) (leaf (dst e))
  have hl := queries.queryLA_cost_le (leaf (src e)) 0 (Nat.zero_le _)
  have hr := queries.queryLA_cost_le (leaf (dst e)) 0 (Nat.zero_le _)
  simp only [projectHierarchyRankArc,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases h : (queries.queryLCA (leaf (src e)) (leaf (dst e))).val with
  | none =>
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    omega
  | some C =>
    have hc := querySplittingChildren_cost F queries C (leaf (src e)) (leaf (dst e))
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realLt_cost]
    cases hp : (Comp.realLt (weight e) (height C)).val <;>
      simp only [hp,if_true,if_false,Bool.false_eq_true,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]
    · omega
    · cases hb : (querySplittingChildren F queries C (leaf (src e)) (leaf (dst e))).val with
      | none => simp only [Comp.pure_cost]; omega
      | some pair =>
        rcases pair with ⟨a,b⟩
        simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
        cases hn : decide (a≠b) <;>
          simp [hn,Comp.emit_cost,Comp.pure_cost] <;> omega

end SSSP.Local
