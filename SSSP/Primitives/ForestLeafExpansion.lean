import SSSP.Primitives.TreeForest
import SSSP.Primitives.DependentTableValues

/-! Expand global terminals by inner trees. Each inner component carries the
numeric global terminal it expands. Fresh copies of inner roots are isolated
and may be removed by the existing terminal-pruning pass. Every parent/depth
record is read, computed and stored by the implementation below. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {n k : ℕ} (base : RootedForest n) (inner : RootedForest k)
    (owner : Fin k → Fin n)

def expandedLocalImage (v : Fin k) : Fin (n+k) :=
  match inner.parent v with
  | none => Fin.castAdd k (owner v)
  | some _ => Fin.natAdd n v

noncomputable def readExpandedLocalImage (v : Fin k) : Comp (Fin (n+k)) :=
  Comp.bind (Comp.emit .arrayRead (inner.parent v)) fun parent =>
  Comp.bind (Comp.emit .branch parent) fun parent =>
    match parent with
    | none => Comp.bind (Comp.emit .arrayRead (owner v)) fun target =>
        Comp.pure (Fin.castAdd k target)
    | some _ => Comp.emit .wordAdd (Fin.natAdd n v)

@[simp] theorem readExpandedLocalImage_val (v : Fin k) :
    (readExpandedLocalImage inner owner v).val = expandedLocalImage inner owner v := by
  cases hp : inner.parent v <;>
    simp [readExpandedLocalImage,expandedLocalImage,hp,Comp.bind_val',Comp.emit_val]

 theorem readExpandedLocalImage_cost (v : Fin k) :
    (readExpandedLocalImage inner owner v).cost = 3 := by
  cases hp : inner.parent v <;>
    simp [readExpandedLocalImage,hp,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

noncomputable def expandedNodeSpec (v : Fin (n+k)) : Option (Fin (n+k)) × ℕ :=
  if h : v.val < n then
    ((base.parent ⟨v.val,h⟩).map (Fin.castAdd k),base.depth ⟨v.val,h⟩)
  else
    let u : Fin k := ⟨v.val-n,by omega⟩
    match inner.parent u with
    | none => (none,0)
    | some p => (some (expandedLocalImage inner owner p),base.depth (owner u)+inner.depth u)

noncomputable def readExpandedNode (v : Fin (n+k)) : Comp (Option (Fin (n+k)) × ℕ) := by
  let test := Comp.emit .wordCmp (decide (v.val < n))
  let branch := Comp.emit .branch test.val
  let result : Comp (Option (Fin (n+k)) × ℕ) :=
    if hb : branch.val = true then
      have h : v.val < n := of_decide_eq_true hb
      Comp.bind (Comp.emit .arrayRead (base.parent ⟨v.val,h⟩)) fun parent =>
      Comp.bind (Comp.emit .arrayRead (base.depth ⟨v.val,h⟩)) fun depth =>
        Comp.emitN .arrayWrite 2 (parent.map (Fin.castAdd k),depth)
    else
      have h : ¬v.val < n := fun hv => hb (by simpa only [branch,test,Comp.emit_val,hv,decide_true])
      let u : Fin k := ⟨v.val-n,by omega⟩
      Comp.bind (Comp.emit .wordSub u) fun u =>
      Comp.bind (Comp.emit .arrayRead (inner.parent u)) fun parent =>
      Comp.bind (Comp.emit .branch parent) fun parent =>
        match parent with
        | none => Comp.emitN .arrayWrite 2 (none,0)
        | some p =>
          Comp.bind (readExpandedLocalImage inner owner p) fun newParent =>
          Comp.bind (Comp.emit .arrayRead (owner u)) fun target =>
          Comp.bind (Comp.emit .arrayRead (base.depth target)) fun globalDepth =>
          Comp.bind (Comp.emit .arrayRead (inner.depth u)) fun localDepth =>
          Comp.bind (Comp.emit .wordAdd (globalDepth+localDepth)) fun depth =>
            Comp.emitN .arrayWrite 2 (some newParent,depth)
  exact ⟨result.val,test.trace++branch.trace++result.trace⟩

@[simp] theorem readExpandedNode_val (v : Fin (n+k)) :
    (readExpandedNode base inner owner v).val = expandedNodeSpec base inner owner v := by
  unfold readExpandedNode expandedNodeSpec
  simp only [Comp.emit_val,decide_eq_true_eq]
  split_ifs with h
  · rfl
  · cases hp : inner.parent ⟨v.val-n,by omega⟩ <;>
      simp only [hp,Comp.bind_val',Comp.emit_val,Comp.emitN_val,readExpandedLocalImage_val]

 theorem readExpandedNode_cost (v : Fin (n+k)) :
    (readExpandedNode base inner owner v).cost ≤ 16 := by
  unfold readExpandedNode
  by_cases h : v.val < n
  · simp only [Comp.emit_val,h,decide_true,↓reduceDIte]
    norm_num [Comp.cost,Comp.bind,Comp.emit,Comp.emitN,List.length_append]
  · simp only [Comp.emit_val,h,decide_false,Bool.false_eq_true,↓reduceDIte]
    cases hp : inner.parent ⟨v.val-n,by omega⟩ with
    | none =>
        norm_num [Comp.cost,Comp.bind,Comp.emit,Comp.emitN,List.length_append,hp]
    | some p =>
        have hc := readExpandedLocalImage_cost inner owner p
        change (readExpandedLocalImage inner owner p).trace.length = 3 at hc
        norm_num [Comp.cost,Comp.bind,Comp.emit,Comp.emitN,List.length_append,hp,hc]

 theorem expandedNodeSpec_base (v : Fin n) :
    expandedNodeSpec base inner owner (Fin.castAdd k v) =
      ((base.parent v).map (Fin.castAdd k),base.depth v) := by
  simp only [expandedNodeSpec,Fin.val_castAdd,v.isLt,↓reduceDIte]

 theorem expandedNodeSpec_fresh (v : Fin k) :
    expandedNodeSpec base inner owner (Fin.natAdd n v) =
      match inner.parent v with
      | none => (none,0)
      | some p => (some (expandedLocalImage inner owner p),base.depth (owner v)+inner.depth v) := by
  have hn : ¬ n+v.val < n := by omega
  simp only [expandedNodeSpec,Fin.val_natAdd,hn,↓reduceDIte,Nat.add_sub_cancel_left]

 theorem expandedLocalImage_depth (v : Fin k) :
    (expandedNodeSpec base inner owner (expandedLocalImage inner owner v)).2 =
      base.depth (owner v)+inner.depth v := by
  cases hp : inner.parent v with
  | none =>
      simp only [expandedLocalImage,hp,expandedNodeSpec_base]
      rw [inner.depth_root v hp,Nat.add_zero]
  | some p =>
      simp only [expandedLocalImage,hp,expandedNodeSpec_fresh]

 theorem expandedNodeSpec_depth_root (v : Fin (n+k))
    (hp : (expandedNodeSpec base inner owner v).1 = none) :
    (expandedNodeSpec base inner owner v).2 = 0 := by
  unfold expandedNodeSpec at hp ⊢
  split_ifs at hp ⊢ with h
  · exact base.depth_root _ (Option.map_eq_none_iff.mp hp)
  · cases he : inner.parent (⟨v.val-n,by omega⟩ : Fin k) with
    | none => simp only [he]
    | some p => simp only [he,reduceCtorEq] at hp

 theorem expandedNodeSpec_depth_parent
    (howner : ∀v p,inner.parent v = some p → owner p = owner v)
    (v p : Fin (n+k)) (hp : (expandedNodeSpec base inner owner v).1 = some p) :
    (expandedNodeSpec base inner owner v).2 = (expandedNodeSpec base inner owner p).2+1 := by
  by_cases h : v.val < n
  · let u : Fin n := ⟨v.val,h⟩
    have hv : v = Fin.castAdd k u := Fin.ext rfl
    rw [hv,expandedNodeSpec_base] at hp ⊢
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [expandedNodeSpec_base]
    exact base.depth_parent u q hq
  · let u : Fin k := ⟨v.val-n,by omega⟩
    have hv : v = Fin.natAdd n u := Fin.ext (by dsimp [u];omega)
    rw [hv,expandedNodeSpec_fresh] at hp ⊢
    cases hparent : inner.parent u with
    | none => simp only [hparent,reduceCtorEq] at hp
    | some q =>
      simp only [hparent,Option.some.injEq] at hp
      simp only [hparent] at hp ⊢
      rw [←hp,expandedLocalImage_depth,howner u q hparent,inner.depth_parent u q hparent]
      omega

noncomputable def buildExpandedForest
    (howner : ∀v p,inner.parent v = some p → owner p = owner v) : Comp (RootedForest (n+k)) :=
  let table := buildDependentTable (readExpandedNode base inner owner)
  have he : ∀v,table.val v = expandedNodeSpec base inner owner v := by
    intro v
    rw [buildDependentTable_val,readExpandedNode_val]
  { val := {
      parent := fun v => (table.val v).1
      depth := fun v => (table.val v).2
      depth_root := by
        intro v hp
        rw [he] at hp ⊢
        exact expandedNodeSpec_depth_root base inner owner v hp
      depth_parent := by
        intro v p hp
        rw [he] at hp ⊢
        rw [he]
        exact expandedNodeSpec_depth_parent base inner owner howner v p hp }
    trace := table.trace }

 theorem buildExpandedForest_cost
    (howner : ∀v p,inner.parent v = some p → owner p = owner v) :
    (buildExpandedForest base inner owner howner).cost ≤ 18*(n+k) := by
  unfold buildExpandedForest
  change (buildDependentTable (readExpandedNode base inner owner)).cost ≤ _
  rw [buildDependentTable_cost]
  have hsum : ((List.finRange (n+k)).map
      (fun v => (readExpandedNode base inner owner v).cost)).sum ≤ 16*(n+k) := by
    calc _ ≤ ((List.finRange (n+k)).map (fun _ => 16)).sum :=
            List.sum_le_sum (fun v _ => readExpandedNode_cost base inner owner v)
         _ = _ := by simp [Nat.mul_comm]
  omega

end SSSP.Primitives
