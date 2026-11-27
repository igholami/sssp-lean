import SSSP.Local.ForestGridClassification
import SSSP.Primitives.TreeForest

/-! Actual flags for flattening equal-class internal parent chains. Terminals
and roots are retained; other nodes are retained when their class changes. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 def forestClassKeep {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) (u : Fin k) : Bool :=
  if terminal u then true else match parent u with
    | none => true
    | some p => decide (classes u≠classes p)

 def testForestClassKeep {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) (u : Fin k) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (terminal u)) fun marked =>
  Comp.bind (Comp.emit .branch marked) fun marked =>
    if marked then Comp.pure true else
      Comp.bind (Comp.emit .arrayRead (parent u)) fun parentId =>
      Comp.bind (Comp.emit .branch parentId) fun parentId => match parentId with
        | none => Comp.pure true
        | some p => Comp.bind (Comp.emit .arrayRead (classes u)) fun own =>
            Comp.bind (Comp.emit .arrayRead (classes p)) fun above =>
              Comp.emit .wordCmp (decide (own≠above))

@[simp] theorem testForestClassKeep_val {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) (u : Fin k) :
    (testForestClassKeep parent terminal classes u).val=forestClassKeep parent terminal classes u := by
  simp only [testForestClassKeep,Comp.bind_val',Comp.emit_val,forestClassKeep]
  cases terminal u <;> cases parent u <;> rfl

 theorem testForestClassKeep_cost {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) (u : Fin k) :
    (testForestClassKeep parent terminal classes u).cost≤7 := by
  simp only [testForestClassKeep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases terminal u <;> cases parent u <;> simp [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

 def scanForestClassKeep {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) :
    List (Fin k) → (Fin k → Bool) → Comp (Fin k → Bool)
  | [],out => Comp.pure out
  | u::rest,out => Comp.bind (testForestClassKeep parent terminal classes u) fun keep =>
      Comp.bind (Comp.emit .arrayWrite (Function.update out u keep)) fun next =>
        scanForestClassKeep parent terminal classes rest next

 theorem scanForestClassKeep_val {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ)
    (nodes : List (Fin k)) (out : Fin k → Bool) (u : Fin k) :
    (scanForestClassKeep parent terminal classes nodes out).val u=
      if u∈nodes then forestClassKeep parent terminal classes u else out u := by
  induction nodes generalizing out with
  | nil => simp [scanForestClassKeep]
  | cons v rest ih =>
    simp only [scanForestClassKeep,Comp.bind_val',Comp.emit_val,testForestClassKeep_val,ih]
    by_cases hm : u∈rest
    · simp [hm]
    · by_cases he : u=v
      · subst v; simp [hm,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

 theorem scanForestClassKeep_cost {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ)
    (nodes : List (Fin k)) (out : Fin k → Bool) :
    (scanForestClassKeep parent terminal classes nodes out).cost≤8*nodes.length := by
  induction nodes generalizing out with
  | nil => rfl
  | cons u rest ih =>
    have ht := testForestClassKeep_cost parent terminal classes u
    have hs := ih (Function.update out u (testForestClassKeep parent terminal classes u).val)
    simp only [scanForestClassKeep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    omega

 def buildForestClassKeep {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) :
    Comp {keep : Fin k → Bool //∀u,keep u=forestClassKeep parent terminal classes u} :=
  let initial := Comp.emitN .arrayWrite k (fun _=>false)
  let run := scanForestClassKeep parent terminal classes (List.finRange k) initial.val
  ⟨⟨run.val,by intro u; rw [scanForestClassKeep_val]; exact if_pos (List.mem_finRange u)⟩,
    initial.trace++run.trace⟩

 theorem buildForestClassKeep_cost {k : ℕ} (parent : Fin k → Option (Fin k))
    (terminal : Fin k → Bool) (classes : Fin k → Option ℕ) :
    (buildForestClassKeep parent terminal classes).cost≤9*k := by
  have hs := scanForestClassKeep_cost parent terminal classes (List.finRange k) (fun _=>false)
  simp only [List.length_finRange] at hs
  simp only [buildForestClassKeep,Comp.cost,List.length_append]
  change (Comp.emitN .arrayWrite k _).cost+(scanForestClassKeep _ _ _ _ _).cost≤_
  rw [Comp.emitN_cost]
  simp only [Comp.emitN_val]
  omega

end SSSP.Local
