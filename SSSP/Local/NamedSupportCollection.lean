import SSSP.Local.AlignedSupportConstruction
import SSSP.Local.BlockAlignmentConstruction

/-! Enumerate actual positive LCA keys and build all their support registers
from the returned alignment flags. Unused zero-height slots are skipped. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

structure NamedSupportRow {states edges keys blocks : ℕ} (N : ℕ)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ)
    (alignment : ComputedBlockAlignment N names keyValues scales) where
  name : Fin keys
  interval : ℝ×ℝ
  positive : 0 < interval.1 ∧interval.1 ≤ interval.2
  width : interval.2 ≤ interval.1*(2 : ℝ)^(26*L N)
  lower_le_key : interval.1 ≤ keyValues name
  lower_le_selected : ∀B,(B,true)∈alignment.flags name →interval.1 ≤ scales B
  upper_eq : interval.2=(N : ℝ)^16*keyValues name

noncomputable def collectNamedSupports {states edges keys blocks : ℕ} (N : ℕ) (hN : 1 ≤ N)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ)
    (alignment : ComputedBlockAlignment N names keyValues scales) :
    List (Fin keys) →Comp (List (NamedSupportRow N names keyValues scales alignment))
  | [] =>Comp.pure []
  | name::rest =>by
    let key:=Comp.emit .arrayRead (keyValues name)
    let positive:=Comp.realLt 0 key.val
    let branch:=Comp.emit .branch positive.val
    let result : Comp (List (NamedSupportRow N names keyValues scales alignment)) :=
      if hp : branch.val=true then by
        have hkey : 0 < key.val :=by
          change decide (0 < key.val)=true at hp
          exact of_decide_eq_true hp
        let flags:=Comp.emit .arrayRead (alignment.flags name)
        let support:=buildAlignedNamedSupport N hN key.val hkey scales flags.val (alignment.selected name)
        let stored:=Comp.emitN .arrayWrite 3 (name,support.val.interval)
        let row : NamedSupportRow N names keyValues scales alignment := {
          name:=stored.val.1
          interval:=stored.val.2
          positive:=support.val.positive
          width:=support.val.width
          lower_le_key:=support.val.lower_le_key
          lower_le_selected:=support.val.lower_le_selected
          upper_eq:=support.val.upper_eq }
        let tail:=collectNamedSupports N hN names keyValues scales alignment rest
        let output:=Comp.emit .arrayWrite (row::tail.val)
        exact {val:=output.val,trace:=flags.trace++support.trace++stored.trace++tail.trace++output.trace}
      else collectNamedSupports N hN names keyValues scales alignment rest
    exact {val:=result.val,trace:=key.trace++positive.trace++branch.trace++result.trace}

@[simp] theorem collectNamedSupports_names {states edges keys blocks : ℕ} (N : ℕ) (hN : 1 ≤ N)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ)
    (alignment : ComputedBlockAlignment N names keyValues scales) (todo : List (Fin keys)) :
    ((collectNamedSupports N hN names keyValues scales alignment todo).val.map NamedSupportRow.name)=
      todo.filter (fun name =>decide (0 < keyValues name)) := by
  induction todo with
  | nil =>rfl
  | cons name rest ih =>
    unfold collectNamedSupports
    simp only [Comp.emit_val,Comp.realLt,List.filter_cons,decide_eq_true_eq]
    by_cases hp : 0 < keyValues name
    · simp only [hp,↓reduceDIte,ite_true,ite_false,Comp.emitN_val,Comp.emit_val,List.map_cons,ih]
    · simp only [hp,↓reduceDIte,ite_true,ite_false,ih]

 theorem collectNamedSupports_cost {states edges keys blocks : ℕ} (N : ℕ) (hN : 1 ≤ N)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ)
    (alignment : ComputedBlockAlignment N names keyValues scales) (todo : List (Fin keys)) :
    (collectNamedSupports N hN names keyValues scales alignment todo).cost ≤ 
      (160*(Nat.log 2 N+1)+124)*todo.length+
        7*(todo.map (fun name =>(alignment.flags name).length)).sum := by
  induction todo with
  | nil =>rfl
  | cons name rest ih =>
    simp only [Nat.mul_add,Nat.mul_one] at ih
    unfold collectNamedSupports
    simp only [Comp.cost,List.length_append,Comp.emit,Comp.realLt,List.length_cons,List.length_nil]
    by_cases hp : 0 < keyValues name
    · simp only [hp,decide_true,↓reduceDIte,List.length_append,Comp.emit,Comp.emitN,
        List.length_replicate,List.length_cons,List.length_nil]
      have hs:=buildAlignedNamedSupport_cost N hN (keyValues name) hp scales (alignment.flags name) (alignment.selected name)
      change 1+1+1+(1+(buildAlignedNamedSupport N hN (keyValues name) hp scales (alignment.flags name)
        (alignment.selected name)).cost+3+(collectNamedSupports N hN names keyValues scales alignment rest).cost+1) ≤ _
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simp only [hp,decide_false,Bool.false_eq_true,↓reduceDIte]
      change 1+1+1+(collectNamedSupports N hN names keyValues scales alignment rest).cost ≤ _
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
      omega

 theorem collectAllNamedSupports_cost {states edges keys blocks : ℕ} (N : ℕ) (hN : 1 ≤ N)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ)
    (alignment : ComputedBlockAlignment N names keyValues scales) :
    (collectNamedSupports N hN names keyValues scales alignment (List.finRange keys)).cost ≤ 
      (160*(Nat.log 2 N+1)+124)*keys+7*blocks := by
  have hc:=collectNamedSupports_cost N hN names keyValues scales alignment (List.finRange keys)
  have hs:=alignment.size
  simp only [List.length_finRange] at hc
  omega

end SSSP.Local
