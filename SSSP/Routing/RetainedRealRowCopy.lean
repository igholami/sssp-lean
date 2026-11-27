import SSSP.Routing.RetainedRealRows
import SSSP.Model.ControlPrimitives

/-! Copy a row into an existing reserved real column. Source cell reads and
all destination/index/counter/control operations are executed. The output
array is a logical view of that fixed storage, never a growing Array.push. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

noncomputable def copyRetainedRealRow {capacity B T : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (row : Fin B) (base : ℕ)
    (fuel sourceCursor targetCursor : ℕ) (out : Array ℝ)
    (size : out.size=T) (sourceBudget : sourceCursor+fuel=rows.length row)
    (targetBudget : targetCursor+fuel≤T) : Comp (Array ℝ×ℕ) :=
  Comp.bind (Comp.wordZeroGuard fuel) fun guard=>
  if stopped : guard.val=true then Comp.pure (out,targetCursor) else
    have positive : 0<fuel :=by
      apply Nat.pos_of_ne_zero
      intro zero
      apply stopped
      rw [guard.property,zero]
      rfl
    let value:=rows.readCell row ⟨sourceCursor,by omega⟩
    let address:=Comp.emit .wordAdd (base+targetCursor)
    let offset:=Comp.emit .wordSub (address.val-base)
    have position : offset.val=targetCursor :=Nat.add_sub_cancel_left _ _
    let stored:=Comp.emit .arrayWrite (address.val,out.set offset.val value.val
      (by rw [position,size];omega))
    let nextSource:=Comp.emit .wordAdd (sourceCursor+1)
    let nextTarget:=Comp.emit .wordAdd (targetCursor+1)
    let remaining:=Comp.emit .wordSub (fuel-1)
    let rest:=copyRetainedRealRow (T:=T) rows row base remaining.val nextSource.val nextTarget.val stored.val.2
      (by simp only [stored,Comp.emit_val,Array.size_set,size])
      (by change sourceCursor+1+(fuel-1)=_;omega) (by change targetCursor+1+(fuel-1)≤T;omega)
    ⟨rest.val,value.trace++address.trace++offset.trace++stored.trace++nextSource.trace++
      nextTarget.trace++remaining.trace++[.call]++rest.trace⟩
termination_by fuel
decreasing_by change fuel-1<fuel;omega

theorem copyRetainedRealRow_cost {capacity B T : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (row : Fin B) (base : ℕ)
    (fuel sourceCursor targetCursor : ℕ) (out : Array ℝ)
    (size : out.size=T) (sourceBudget : sourceCursor+fuel=rows.length row)
    (targetBudget : targetCursor+fuel≤T) :
    (copyRetainedRealRow rows row base fuel sourceCursor targetCursor out size sourceBudget targetBudget).cost≤17*fuel+2 :=by
  induction fuel generalizing sourceCursor targetCursor out with
  | zero=>
    rw [copyRetainedRealRow]
    simp [Comp.bind_cost',Comp.wordZeroGuard_val]
  | succ fuel ih=>
    rw [copyRetainedRealRow,Comp.bind_cost']
    simp only [Comp.wordZeroGuard_cost,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    have rest:=ih (sourceCursor+1) (targetCursor+1)
      (out.set targetCursor (rows.readCell row ⟨sourceCursor,by omega⟩).val (by omega))
      (by simp [size]) (by omega) (by omega)
    have readCost:=RetainedRealRows.readCell_cost rows row ⟨sourceCursor,by omega⟩
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    unfold Comp.cost at rest readCost
    omega

theorem copyRetainedRealRow_shape {capacity B T : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (row : Fin B) (base : ℕ)
    (fuel sourceCursor targetCursor : ℕ) (out : Array ℝ)
    (size : out.size=T) (sourceBudget : sourceCursor+fuel=rows.length row)
    (targetBudget : targetCursor+fuel≤T) :
    let result:=(copyRetainedRealRow rows row base fuel sourceCursor targetCursor out size sourceBudget targetBudget).val
    result.1.size=T ∧result.2=targetCursor+fuel :=by
  induction fuel generalizing sourceCursor targetCursor out with
  | zero=>
    rw [copyRetainedRealRow]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,Nat.add_zero]
    exact ⟨size,trivial⟩
  | succ fuel ih=>
    rw [copyRetainedRealRow]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    have ready:=ih (sourceCursor+1) (targetCursor+1)
      (out.set targetCursor (rows.readCell row ⟨sourceCursor,by omega⟩).val (by omega))
      (by simp [size]) (by omega) (by omega)
    refine ⟨ready.1,?_⟩
    simpa only [Nat.add_assoc,Nat.add_comm 1 fuel] using ready.2

theorem copyRetainedRealRow_correct {capacity B T : ℕ} {live : List (ScalarSpan capacity)}
    (rows : RetainedRealRows capacity B live) (row : Fin B) (base : ℕ)
    (fuel sourceCursor targetCursor : ℕ) (out : Array ℝ)
    (size : out.size=T) (sourceBudget : sourceCursor+fuel=rows.length row)
    (targetBudget : targetCursor+fuel≤T) (spec : ℕ→ℝ)
    (old : ∀i,∀hi : i<out.size,i<targetCursor → out[i]'hi=spec i)
    (segment : ∀j,∀hj : j<fuel,(rows.readCell row ⟨sourceCursor+j,by omega⟩).val=
      spec (targetCursor+j)) :
    let result:=(copyRetainedRealRow rows row base fuel sourceCursor targetCursor out size sourceBudget targetBudget).val
    result.1.size=T ∧result.2=targetCursor+fuel ∧
      ∀i,∀hi : i<result.1.size,i<result.2 → result.1[i]'hi=spec i :=by
  induction fuel generalizing sourceCursor targetCursor out with
  | zero=>
    rw [copyRetainedRealRow]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,decide_true,↓reduceDIte,Comp.pure_val,Nat.add_zero]
    exact ⟨size,trivial,old⟩
  | succ fuel ih=>
    rw [copyRetainedRealRow]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,
      and_false,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.emit_val,
      Nat.add_sub_cancel_left,Nat.add_sub_cancel]
    have first:=segment 0 (by omega)
    simp only [Nat.add_zero] at first
    have ready:=ih (sourceCursor+1) (targetCursor+1)
      (out.set targetCursor (rows.readCell row ⟨sourceCursor,by omega⟩).val (by omega))
      (by simp [size]) (by omega) (by omega) ?_ ?_
    · refine ⟨ready.1,?_,ready.2.2⟩
      simpa only [Nat.add_assoc,Nat.add_comm 1 fuel] using ready.2.1
    · intro i hi written
      by_cases same : i=targetCursor
      · subst i
        simpa only [Array.getElem_set,ite_true] using first
      · have prior : i<targetCursor :=by omega
        simpa [Array.getElem_set,same,Ne.symm same] using old i (by simpa using hi) prior
    · intro j hj
      have tail:=segment (j+1) (by omega)
      have source : sourceCursor+1+j=sourceCursor+(j+1) :=by omega
      have target : targetCursor+1+j=targetCursor+(j+1) :=by omega
      simpa only [source,target] using tail

end SSSP.Routing
