import SSSP.Primitives.TreeRootArrayConstruction
import SSSP.Primitives.DependentTableValues

/-! Materialize a component label at every forest node. Terminal labels are
scattered to computed roots, then read through the stored root cache. Presence
and label consistency are erased proofs, never existential selectors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {k s g : ℕ} (F : RootedForest k) (terminal : Fin s → Fin k)
    (label : Fin s → Fin g)

noncomputable def scatterForestRootLabels (roots : Fin k → Fin k) :
    List (Fin s) → (Fin k → Option (Fin g)) → Comp (Fin k → Option (Fin g))
  | [],out => Comp.pure out
  | v :: rest,out =>
      Comp.bind (scatterForestRootLabels roots rest out) fun tail =>
      Comp.bind (Comp.emit .arrayRead (terminal v)) fun leaf =>
      Comp.bind (Comp.emit .arrayRead (roots leaf)) fun root =>
      Comp.bind (Comp.emit .arrayRead (label v)) fun value =>
        Comp.emit .arrayWrite (Function.update tail root (some value))

 theorem scatterForestRootLabels_at
    (roots : Fin k → Fin k)
    (consistent : ∀u v,roots (terminal u) = roots (terminal v) → label u = label v)
    (nodes : List (Fin s)) (out : Fin k → Option (Fin g))
    (v : Fin s) (hv : v ∈ nodes) :
    (scatterForestRootLabels terminal label roots nodes out).val (roots (terminal v)) = some (label v) := by
  induction nodes with
  | nil => simp at hv
  | cons u rest ih =>
      simp only [scatterForestRootLabels,Comp.bind_val',Comp.emit_val]
      by_cases he : roots (terminal v) = roots (terminal u)
      · rw [he,Function.update_self,consistent v u he]
      · rw [Function.update_of_ne he]
        have hvu : v ≠ u := by intro h;subst u;exact he rfl
        exact ih (List.mem_of_ne_of_mem hvu hv)

@[simp] theorem scatterForestRootLabels_cost (roots : Fin k → Fin k)
    (nodes : List (Fin s)) (out : Fin k → Option (Fin g)) :
    (scatterForestRootLabels terminal label roots nodes out).cost = 4*nodes.length := by
  induction nodes with
  | nil => rfl
  | cons u rest ih =>
      simp only [scatterForestRootLabels,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
      omega

structure ForestComponentLabels where
  owner : Fin k → Fin g
  descendant : ∀v t,F.IsAncestor v (terminal t) → owner v = label t
  parent : ∀v p,F.parent v = some p → owner v = owner p

noncomputable def buildForestComponentLabels
    (consistent : ∀u v,F.rootOf (terminal u) = F.rootOf (terminal v) → label u = label v)
    (complete : ∀v,∃t,F.IsAncestor v (terminal t)) :
    Comp (ForestComponentLabels F terminal label) := by
  let roots := buildStoredComponentRoots F
  have hroots : roots.val = F.rootOf := buildStoredComponentRoots_correct F
  let initial := Comp.emitN .arrayWrite k (fun _ : Fin k => (none : Option (Fin g)))
  let rootLabels := scatterForestRootLabels terminal label roots.val (List.finRange s) initial.val
  have hrootAt : ∀t,rootLabels.val (F.rootOf (terminal t)) = some (label t) := by
    intro t
    have h := scatterForestRootLabels_at terminal label roots.val
      (by simpa only [hroots] using consistent) (List.finRange s) initial.val t (List.mem_finRange _)
    change (scatterForestRootLabels terminal label roots.val (List.finRange s) initial.val).val
      (F.rootOf (terminal t)) = _
    simpa only [hroots] using h
  have hpresent : ∀v,(rootLabels.val (roots.val v)).isSome = true := by
    intro v
    obtain ⟨t,ht⟩ := complete v
    have hr := F.rootOf_eq_of_isAncestor ht
    rw [hroots,←hr,hrootAt]
    rfl
  let readOwner := fun v : Fin k =>
    let root := Comp.emit .arrayRead (roots.val v)
    let value := Comp.emit .arrayRead (rootLabels.val root.val)
    (⟨value.val.get (hpresent v),root.trace++value.trace⟩ : Comp (Fin g))
  let owners := buildDependentTable readOwner
  have howner : ∀v,rootLabels.val (F.rootOf v) = some (owners.val v) := by
    intro v
    rw [buildDependentTable_val]
    change rootLabels.val (F.rootOf v) = some ((rootLabels.val (roots.val v)).get (hpresent v))
    rw [←hroots]
    exact (Option.some_get (hpresent v)).symm
  have hdesc : ∀v t,F.IsAncestor v (terminal t) → owners.val v = label t := by
    intro v t ht
    apply Option.some.inj
    rw [←howner,←hrootAt]
    rw [F.rootOf_eq_of_isAncestor ht]
  have hparent : ∀v p,F.parent v = some p → owners.val v = owners.val p := by
    intro v p hp
    apply Option.some.inj
    rw [←howner,←howner,F.rootOf_parent hp]
  exact {
    val := ⟨owners.val,hdesc,hparent⟩
    trace := roots.trace++initial.trace++rootLabels.trace++owners.trace }

 theorem buildForestComponentLabels_cost
    (consistent : ∀u v,F.rootOf (terminal u) = F.rootOf (terminal v) → label u = label v)
    (complete : ∀v,∃t,F.IsAncestor v (terminal t)) :
    (buildForestComponentLabels F terminal label consistent complete).cost ≤ 31*k+4*s+1 := by
  have hr := buildStoredComponentRoots_cost F
  unfold buildForestComponentLabels
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change (buildStoredComponentRoots F).cost+k+
    (scatterForestRootLabels terminal label (buildStoredComponentRoots F).val (List.finRange s) _).cost+
    (buildDependentTable _).cost ≤ _
  rw [scatterForestRootLabels_cost,List.length_finRange]
  rw [buildDependentTable_cost]
  simp only [Comp.cost,Comp.emit,List.length_append,List.length_cons,List.length_nil,
    List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  change (buildStoredComponentRoots F).cost+k+4*s+(2*k+k*2) ≤ _
  omega

 theorem ForestComponentLabels.roots_injective
    (out : ForestComponentLabels F terminal label)
    (complete : ∀v,∃t,F.IsAncestor v (terminal t))
    (separate : ∀u v,label u = label v → F.rootOf (terminal u) = F.rootOf (terminal v))
    {u v : Fin k} (hu : F.parent u = none) (hv : F.parent v = none)
    (he : out.owner u = out.owner v) : u = v := by
  obtain ⟨a,ha⟩ := complete u
  obtain ⟨b,hb⟩ := complete v
  have hab : label a = label b := (out.descendant u a ha).symm.trans (he.trans (out.descendant v b hb))
  have hr := separate a b hab
  have hru : F.rootOf u = u := by
    change F.ancestorAt u 0 = u
    have hd := F.depth_root u hu
    simpa only [hd] using F.ancestorAt_depth u
  have hrv : F.rootOf v = v := by
    change F.ancestorAt v 0 = v
    have hd := F.depth_root v hv
    simpa only [hd] using F.ancestorAt_depth v
  rw [F.rootOf_eq_of_isAncestor ha,F.rootOf_eq_of_isAncestor hb,hru,hrv] at hr
  exact hr

end SSSP.Primitives
