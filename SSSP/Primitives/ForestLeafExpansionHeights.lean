import SSSP.Primitives.ForestLeafExpansion

/-! Copy height registers for terminal expansion. An expanded terminal receives
its inner root's height; other global nodes retain their height. Fresh inner
nodes copy their input height. No real arithmetic or comparison is needed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical
variable {n k : ℕ} (inner : RootedForest k) (owner : Fin k → Fin n)
    (height : Fin k → ℝ)

noncomputable def scanExpansionRootHeights :
    List (Fin k) → (Fin n → ℝ) → Comp (Fin n → ℝ)
  | [],out => Comp.pure out
  | v :: rest,out =>
      Comp.bind (Comp.emit .arrayRead (inner.parent v)) fun parent =>
      Comp.bind (Comp.emit .branch parent) fun parent =>
      Comp.bind (scanExpansionRootHeights rest out) fun tail =>
        match parent with
        | some _ => Comp.pure tail
        | none =>
          Comp.bind (Comp.emit .arrayRead (owner v)) fun target =>
          Comp.bind (Comp.emit .arrayRead (height v)) fun source =>
          Comp.bind (Comp.emit .realCopy source) fun copied =>
            Comp.emit .arrayWrite (Function.update tail target copied)

 theorem scanExpansionRootHeights_untouched (nodes : List (Fin k)) (out : Fin n → ℝ)
    (u : Fin n) (h : ∀v ∈ nodes,inner.parent v = none → owner v ≠ u) :
    (scanExpansionRootHeights inner owner height nodes out).val u = out u := by
  induction nodes with
  | nil => rfl
  | cons v rest ih =>
      simp only [scanExpansionRootHeights,Comp.bind_val',Comp.emit_val]
      cases hp : inner.parent v with
      | some p =>
          exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      | none =>
          simp only [Comp.bind_val',Comp.emit_val]
          rw [Function.update_of_ne (Ne.symm (h v List.mem_cons_self hp))]
          exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw))

 theorem scanExpansionRootHeights_root
    (hinj : ∀u v,inner.parent u = none → inner.parent v = none → owner u = owner v → u = v)
    (nodes : List (Fin k)) (out : Fin n → ℝ) (u : Fin k)
    (hu : inner.parent u = none) (hmem : u ∈ nodes) :
    (scanExpansionRootHeights inner owner height nodes out).val (owner u) = height u := by
  induction nodes with
  | nil => simp at hmem
  | cons v rest ih =>
      simp only [scanExpansionRootHeights,Comp.bind_val',Comp.emit_val]
      cases hp : inner.parent v with
      | some p =>
          have hne : u ≠ v := by intro he;subst v;rw [hu] at hp;cases hp
          exact ih (List.mem_of_ne_of_mem hne hmem)
      | none =>
          simp only [Comp.bind_val',Comp.emit_val]
          by_cases ho : owner u = owner v
          · have he : u = v := hinj u v hu hp ho
            subst v
            rw [Function.update_self]
          · rw [Function.update_of_ne ho]
            have hne : u ≠ v := by intro he;exact ho (congrArg owner he)
            exact ih (List.mem_of_ne_of_mem hne hmem)

 theorem scanExpansionRootHeights_cost (nodes : List (Fin k)) (out : Fin n → ℝ) :
    (scanExpansionRootHeights inner owner height nodes out).cost ≤ 6*nodes.length := by
  induction nodes with
  | nil => rfl
  | cons v rest ih =>
      simp only [scanExpansionRootHeights,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      cases hp : inner.parent v <;>
        simp only [hp,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost,List.length_cons] <;> omega

noncomputable def readExpansionHeight (global : Fin n → ℝ) (v : Fin (n+k)) : Comp ℝ := by
  let test := Comp.emit .wordCmp (decide (v.val < n))
  let branch := Comp.emit .branch test.val
  let run : Comp ℝ := if hb : branch.val = true then
    have h : v.val < n := of_decide_eq_true hb
    Comp.bind (Comp.emit .arrayRead (global ⟨v.val,h⟩)) fun value => Comp.emit .realCopy value
  else
    have h : ¬v.val < n := fun hv => hb (by simpa only [branch,test,Comp.emit_val,hv,decide_true])
    let u : Fin k := ⟨v.val-n,by omega⟩
    Comp.bind (Comp.emit .wordSub u) fun u =>
    Comp.bind (Comp.emit .arrayRead (height u)) fun value => Comp.emit .realCopy value
  exact ⟨run.val,test.trace++branch.trace++run.trace⟩

 theorem readExpansionHeight_base (global : Fin n → ℝ) (v : Fin n) :
    (readExpansionHeight height global (Fin.castAdd k v)).val = global v := by
  simp only [readExpansionHeight,Comp.emit_val,Fin.val_castAdd,v.isLt,decide_true,↓reduceDIte,
    Comp.bind_val']

 theorem readExpansionHeight_fresh (global : Fin n → ℝ) (v : Fin k) :
    (readExpansionHeight height global (Fin.natAdd n v)).val = height v := by
  have h : ¬n+v.val < n := by omega
  simp only [readExpansionHeight,Comp.emit_val,Fin.val_natAdd,h,decide_false,Bool.false_eq_true,
    ↓reduceDIte,Nat.add_sub_cancel_left,Comp.bind_val']

 theorem readExpansionHeight_cost (global : Fin n → ℝ) (v : Fin (n+k)) :
    (readExpansionHeight height global v).cost ≤ 5 := by
  unfold readExpansionHeight
  by_cases h : v.val < n
  · simp only [Comp.emit_val,h,decide_true,↓reduceDIte]
    norm_num [Comp.cost,Comp.bind,Comp.emit,List.length_append]
  · simp only [Comp.emit_val,h,decide_false,Bool.false_eq_true,↓reduceDIte]
    norm_num [Comp.cost,Comp.bind,Comp.emit,List.length_append]

noncomputable def buildExpansionHeights (global : Fin n → ℝ) : Comp (Fin (n+k) → ℝ) :=
  Comp.bind (scanExpansionRootHeights inner owner height (List.finRange k) global) fun updated =>
    buildDependentTable (readExpansionHeight height updated)

 theorem buildExpansionHeights_local
    (hinj : ∀u v,inner.parent u = none → inner.parent v = none → owner u = owner v → u = v)
    (global : Fin n → ℝ) (v : Fin k) :
    (buildExpansionHeights inner owner height global).val (expandedLocalImage inner owner v) = height v := by
  simp only [buildExpansionHeights,Comp.bind_val',buildDependentTable_val]
  cases hp : inner.parent v with
  | none =>
      simp only [expandedLocalImage,hp,readExpansionHeight_base]
      exact scanExpansionRootHeights_root inner owner height hinj _ _ v hp (List.mem_finRange _)
  | some p => simp only [expandedLocalImage,hp,readExpansionHeight_fresh]

 theorem buildExpansionHeights_cost (global : Fin n → ℝ) :
    (buildExpansionHeights inner owner height global).cost ≤ 7*n+13*k := by
  have hs := scanExpansionRootHeights_cost inner owner height (List.finRange k) global
  simp only [List.length_finRange] at hs
  let updated := (scanExpansionRootHeights inner owner height (List.finRange k) global).val
  have hr : (buildDependentTable (readExpansionHeight height updated)).cost ≤ 7*(n+k) := by
    rw [buildDependentTable_cost]
    have hh : ((List.finRange (n+k)).map (fun v => (readExpansionHeight height updated v).cost)).sum ≤
        5*(n+k) := by
      calc _ ≤ ((List.finRange (n+k)).map (fun _ => 5)).sum :=
              List.sum_le_sum (fun v _ => readExpansionHeight_cost height updated v)
           _ = _ := by simp [Nat.mul_comm]
    omega
  simp only [buildExpansionHeights,Comp.bind_cost']
  change _+(buildDependentTable (readExpansionHeight height updated)).cost ≤ _
  omega
end SSSP.Primitives
