import SSSP.Model.ControlPrimitives

/-! Indexed threshold scanning over existing retained source columns. The
reader is executed for each inspected row; the returned cursor is the first
row not strictly below the scaled threshold. No list suffix is constructed. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model

noncomputable def runRoutingBelowCursor {n : ℕ} (readWeight : Fin n→Comp ℝ)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) : Comp ℕ :=
  (Comp.wordZeroGuard fuel).bind fun guard =>
  if stopped : guard.val=true then Comp.pure cursor else
    have positive : 0<fuel :=by
      by_contra not
      have zero : fuel=0 :=by omega
      exact stopped (by rw [guard.property,zero];rfl)
    let row : Fin n:=⟨cursor,by omega⟩
    let weight:=Comp.invoke fun _=>readWeight row
    let scaled:=Comp.invoke fun _=>Comp.doubleReal exponent weight.val
    let comparison:=Comp.realLt scaled.val lower
    let tested : Comp Bool:=⟨comparison.val,weight.trace++scaled.trace++comparison.trace⟩
    tested.bind fun test =>
    (Comp.emit .branch test).bind fun below =>
      if below then
        let next:=Comp.emit .wordAdd (cursor+1)
        let remaining:=Comp.emit .wordSub (fuel-1)
        let tail:=runRoutingBelowCursor readWeight exponent lower remaining.val next.val
          (by change cursor+1+(fuel-1)≤n;omega)
        ⟨tail.val,next.trace++remaining.trace++[Op.call]++tail.trace⟩
      else
        Comp.pure cursor
termination_by fuel
decreasing_by change fuel-1<fuel;omega

/-- Pure denotation used only by proofs of the threshold scan. -/
noncomputable def routingBelowCursorReference {n : ℕ} (readWeight : Fin n→Comp ℝ)
    (exponent : ℕ) (lower : ℝ) :
    (fuel cursor : ℕ)→cursor+fuel≤n→ℕ
  | 0,cursor,_ =>cursor
  | fuel+1,cursor,bounds =>
    if (2:ℝ)^exponent*(readWeight ⟨cursor,by omega⟩).val<lower then
      routingBelowCursorReference readWeight exponent lower fuel (cursor+1) (by omega)
    else cursor

 theorem runRoutingBelowCursor_val {n : ℕ} (readWeight : Fin n→Comp ℝ)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) :
    (runRoutingBelowCursor readWeight exponent lower fuel cursor bounds).val=
      routingBelowCursorReference readWeight exponent lower fuel cursor bounds :=by
  induction fuel generalizing cursor with
  | zero =>rw [runRoutingBelowCursor];simp [Comp.bind_val',Comp.wordZeroGuard_val,routingBelowCursorReference]
  | succ fuel ih =>
    rw [runRoutingBelowCursor,routingBelowCursorReference]
    simp only [Comp.bind_val',Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
      decide_false,Bool.false_eq_true,↓reduceDIte,Comp.invoke_val,Comp.doubleReal_val,Comp.realLt,
      Comp.emit_val,Nat.add_sub_cancel]
    by_cases below : (2:ℝ)^exponent*(readWeight ⟨cursor,by omega⟩).val<lower
    · simp only [below,decide_true,↓reduceIte,Comp.pure_val]
      exact ih (cursor+1) (by omega)
    · simp only [below,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_val]


 theorem runRoutingBelowCursor_bounds {n : ℕ} (readWeight : Fin n→Comp ℝ)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n) :
    cursor≤(runRoutingBelowCursor readWeight exponent lower fuel cursor bounds).val ∧
      (runRoutingBelowCursor readWeight exponent lower fuel cursor bounds).val≤cursor+fuel :=by
  rw [runRoutingBelowCursor_val]
  induction fuel generalizing cursor with
  | zero =>simp [routingBelowCursorReference]
  | succ fuel ih =>
    rw [routingBelowCursorReference]
    split_ifs
    · have bound:=ih (cursor+1) (by omega)
      omega
    · omega

 theorem runRoutingBelowCursor_cost {n : ℕ} (readWeight : Fin n→Comp ℝ)
    (exponent : ℕ) (lower : ℝ) (fuel cursor : ℕ) (bounds : cursor+fuel≤n)
    (B : ℕ) (readerCost : ∀i,(readWeight i).cost≤B) :
    (runRoutingBelowCursor readWeight exponent lower fuel cursor bounds).cost≤(B+5*exponent+12)*fuel+2 :=by
  induction fuel generalizing cursor with
  | zero =>rw [runRoutingBelowCursor];simp [Comp.bind_cost',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost]
  | succ fuel ih =>
    rw [runRoutingBelowCursor]
    dsimp only [Comp.realLt,Comp.emit]
    simp only [Comp.bind_cost',Comp.bind_val',Comp.wordZeroGuard_val,Comp.wordZeroGuard_cost,
      Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,↓reduceDIte,
      Comp.emit_cost,Comp.emit_val,Comp.invoke_val]
    split_ifs with below
    · have tail:=ih (cursor+1) (by omega)
      have reader:=readerCost ⟨cursor,by omega⟩
      simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil,Comp.invoke_trace,
        Comp.emit, List.length_singleton,Comp.realLt,below,↓reduceIte,Nat.add_sub_cancel] at *
      have scaled:=Comp.doubleReal_cost exponent (readWeight ⟨cursor,by omega⟩).val
      simp only [Comp.cost] at scaled
      nlinarith
    · have reader:=readerCost ⟨cursor,by omega⟩
      simp only [Comp.cost,List.length_append,Comp.invoke_trace,List.length_cons,List.length_nil,
        Comp.realLt,Comp.emit,List.length_singleton,below,↓reduceIte,Comp.pure,List.length_nil] at *
      have scaled:=Comp.doubleReal_cost exponent (readWeight ⟨cursor,by omega⟩).val
      simp only [Comp.cost] at scaled
      nlinarith

/-- Begin from actual cached source-size and cursor registers. -/
noncomputable def scanRoutingBelowCursor {n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ) (lower : ℝ)
    (cursor : ℕ) (bounds : cursor≤n) : Comp ℕ :=
  let remaining:=Comp.emit .wordSub (sizeWord-cursor)
  let result:=Comp.invoke fun _=>runRoutingBelowCursor readWeight exponent lower remaining.val cursor
    (by change cursor+(sizeWord-cursor)≤n;omega)
  ⟨result.val,remaining.trace++result.trace⟩

 theorem scanRoutingBelowCursor_bounds {n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ) (lower : ℝ)
    (cursor : ℕ) (bounds : cursor≤n) :
    cursor≤(scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower cursor bounds).val ∧
      (scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower cursor bounds).val≤n :=by
  have result:=runRoutingBelowCursor_bounds readWeight exponent lower (sizeWord-cursor) cursor (by omega)
  change cursor≤(runRoutingBelowCursor readWeight exponent lower (sizeWord-cursor) cursor _).val ∧ _
  constructor
  · exact result.1
  · exact result.2.trans (by omega)

 theorem scanRoutingBelowCursor_cost {n : ℕ} (sizeWord : ℕ) (size_eq : sizeWord=n)
    (readWeight : Fin n→Comp ℝ) (exponent : ℕ) (lower : ℝ)
    (cursor : ℕ) (bounds : cursor≤n) (B : ℕ) (readerCost : ∀i,(readWeight i).cost≤B) :
    (scanRoutingBelowCursor sizeWord size_eq readWeight exponent lower cursor bounds).cost≤
      (B+5*exponent+12)*(sizeWord-cursor)+4 :=by
  have result:=runRoutingBelowCursor_cost readWeight exponent lower (sizeWord-cursor) cursor (by omega) B readerCost
  unfold scanRoutingBelowCursor
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.invoke_trace,List.length_singleton,
    List.length_cons,List.length_nil,Comp.emit_val]
  simp only [Comp.cost] at result
  omega

end SSSP.Routing
