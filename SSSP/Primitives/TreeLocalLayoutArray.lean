import SSSP.Primitives.TreeLocalLayoutConstruction
import SSSP.Primitives.TreeComponentConstruction

/-! Keep one local-index array and only the active component inverse/code rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure StoredLocalLayoutState (k B : ℕ) where
  indices : Fin (k+1) → ℕ
  indices_bound : ∀ v,indices v<B
  codes : Fin (k+1) → Fin (2^(2*B))
  inverse : Fin (k+1) → Array (Fin (k+1))

def IsUnmarkedComponentTop {k : ℕ} (F : RootedForest k) (B : ℕ) (u : Fin (k+1)) : Prop :=
  isMarked F B u=false ∧ compTop F B u=u

def StoredLocalGroupCorrect {k : ℕ} (F : RootedForest k) (B : ℕ)
    (u : Fin (k+1)) (state : StoredLocalLayoutState k B) : Prop :=
  (state.codes u).val=bitsToNat (unmarkedShapeBits F B u) ∧
  (state.inverse u).toList=unmarkedPreorder F B u ∧
  ∀ v∈unmarkedPreorder F B u,
    ∃ hi : state.indices v<(unmarkedPreorder F B u).length,
      (unmarkedPreorder F B u)[state.indices v]'hi=v

def writeStoredLocalComponent {k : ℕ} {F : RootedForest k} {B : ℕ}
    (root : Fin (k+1)) (state : StoredLocalLayoutState k B)
    (component : StoredLocalComponent F B root state.indices) : Comp (StoredLocalLayoutState k B) :=
  Comp.emitN .arrayWrite 2 {
    indices := component.indices
    indices_bound := component.indices_bound
    codes := Function.update state.codes root component.code
    inverse := Function.update state.inverse root component.inverse }

noncomputable def storedLocalLayoutStep {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (root : Fin (k+1)) (state : StoredLocalLayoutState k B) : Comp (StoredLocalLayoutState k B) :=
  let markRead := Comp.emit .arrayRead (marked.val root)
  let topRead := Comp.emit .arrayRead (tops.val root)
  let same := Comp.emit .wordCmp (decide (topRead.val=root))
  let active := Comp.emit .wordBit (!markRead.val && same.val)
  let work := if ha : active.val=true then
    have hm : isMarked F B root=false := by
      have hh := (Bool.and_eq_true _ _).mp ha
      have hf : marked.val root=false := by simpa [markRead] using hh.1
      exact (marked.property root).symm.trans hf
    let component := buildStoredLocalComponent F B input root hm state.indices state.indices_bound
    let written := writeStoredLocalComponent root state component.val
    {val := written.val,trace := component.trace++written.trace}
    else Comp.pure state
  {val := work.val,trace := markRead.trace++topRead.trace++same.trace++active.trace++work.trace}

theorem storedLocalLayoutStep_self {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (root : Fin (k+1)) (state : StoredLocalLayoutState k B)
    (hr : IsUnmarkedComponentTop F B root) :
    StoredLocalGroupCorrect F B root (storedLocalLayoutStep F B input marked tops root state).val := by
  simp only [storedLocalLayoutStep,Comp.emit_val,marked.property,tops.property,hr.1,hr.2,
    Bool.not_false,decide_true,Bool.and_self,ite_true,↓reduceDIte]
  simp only [writeStoredLocalComponent,Comp.emitN_val,StoredLocalGroupCorrect,Function.update_self]
  exact ⟨(buildStoredLocalComponent F B input root hr.1 state.indices state.indices_bound).val.code_eq,
    (buildStoredLocalComponent F B input root hr.1 state.indices state.indices_bound).val.inverse_eq,
    (buildStoredLocalComponent F B input root hr.1 state.indices state.indices_bound).val.indices_member⟩

theorem distinct_unmarkedComponents {k : ℕ} (F : RootedForest k) (B : ℕ)
    (u v : Fin (k+1)) (hu : IsUnmarkedComponentTop F B u) (hv : IsUnmarkedComponentTop F B v)
    (hne : u≠v) (x : Fin (k+1)) (hx : x∈unmarkedPreorder F B u) :
    x∉unmarkedPreorder F B v := by
  intro hy
  have hux:=unmarkedPreorder_compTop F B u x hu.1 hx
  have hvx:=unmarkedPreorder_compTop F B v x hv.1 hy
  rw [hu.2] at hux
  rw [hv.2] at hvx
  exact hne (hux.symm.trans hvx)

theorem storedLocalLayoutStep_other {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (root u : Fin (k+1)) (state : StoredLocalLayoutState k B)
    (hu : IsUnmarkedComponentTop F B u) (hne : u≠root)
    (hi : StoredLocalGroupCorrect F B u state) :
    StoredLocalGroupCorrect F B u (storedLocalLayoutStep F B input marked tops root state).val := by
  simp only [storedLocalLayoutStep,Comp.emit_val,marked.property,tops.property]
  by_cases hr : IsUnmarkedComponentTop F B root
  · simp only [hr.1,hr.2,Bool.not_false,decide_true,Bool.and_self,ite_true,↓reduceDIte,
      writeStoredLocalComponent,Comp.emitN_val,StoredLocalGroupCorrect,Function.update_of_ne hne]
    refine ⟨hi.1,hi.2.1,?_⟩
    intro v hv
    have hout := (buildStoredLocalComponent F B input root hr.1 state.indices state.indices_bound).val.indices_outside
      v (distinct_unmarkedComponents F B u root hu hr hne v hv)
    simpa only [hout] using hi.2.2 v hv
  · have hflag : (!isMarked F B root && decide (compTop F B root=root))=false := by
      cases hm : isMarked F B root <;> by_cases ht : compTop F B root=root <;>
        simp_all [IsUnmarkedComponentTop]
    simp only [hflag,Bool.false_eq_true,ite_false,↓reduceDIte,Comp.pure_val]
    exact hi

noncomputable def storedLocalLayoutLoop {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v}) :
    List (Fin (k+1)) → StoredLocalLayoutState k B → Comp (StoredLocalLayoutState k B)
  | [],state => Comp.pure state
  | root::rest,state => Comp.bind (storedLocalLayoutStep F B input marked tops root state)
      (storedLocalLayoutLoop F B input marked tops rest)

theorem storedLocalLayoutLoop_correct {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (vertices : List (Fin (k+1))) (state : StoredLocalLayoutState k B)
    (hi : ∀ u,IsUnmarkedComponentTop F B u → u∉vertices → StoredLocalGroupCorrect F B u state) :
    ∀ u,IsUnmarkedComponentTop F B u →
      StoredLocalGroupCorrect F B u (storedLocalLayoutLoop F B input marked tops vertices state).val := by
  induction vertices generalizing state with
  | nil => intro u hu;exact hi u hu (by simp)
  | cons root rest ih =>
    simp only [storedLocalLayoutLoop,Comp.bind_val']
    apply ih
    intro u hu hn
    by_cases he : u=root
    · subst root
      exact storedLocalLayoutStep_self F B input marked tops u state hu
    · apply storedLocalLayoutStep_other F B input marked tops root u state hu he
      exact hi u hu (by simp [he,hn])

theorem storedLocalLayoutStep_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (root : Fin (k+1)) (state : StoredLocalLayoutState k B) :
    (storedLocalLayoutStep F B input marked tops root state).cost≤7+
      32*(if IsUnmarkedComponentTop F B root then (unmarkedPreorder F B root).length else 0) := by
  unfold storedLocalLayoutStep
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  by_cases hr : IsUnmarkedComponentTop F B root
  · have hc := buildStoredLocalComponent_cost F B input root hr.1 state.indices state.indices_bound
    simp only [marked.property,tops.property,hr.1,hr.2,Comp.emit_val,Bool.not_false,
      decide_true,Bool.and_self,ite_true,↓reduceDIte,hr]
    simp only [List.length_append,writeStoredLocalComponent,Comp.emitN,List.length_replicate]
    change 0+1+(0+1)+(0+1)+(0+1)+
      ((buildStoredLocalComponent F B input root hr.1 state.indices state.indices_bound).cost+2)≤_
    omega
  · have hflag : (!isMarked F B root && decide (compTop F B root=root))=false := by
      cases hm : isMarked F B root <;> by_cases ht : compTop F B root=root <;>
        simp_all [IsUnmarkedComponentTop]
    simp only [marked.property,tops.property,Comp.emit_val,hflag,Bool.false_eq_true,ite_false,↓reduceDIte,
      Comp.pure, List.length_nil,hr]
    omega

theorem storedLocalLayoutLoop_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (vertices : List (Fin (k+1))) (state : StoredLocalLayoutState k B) :
    (storedLocalLayoutLoop F B input marked tops vertices state).cost≤7*vertices.length+
      32*(vertices.map (fun u =>
        if IsUnmarkedComponentTop F B u then (unmarkedPreorder F B u).length else 0)).sum := by
  induction vertices generalizing state with
  | nil => rfl
  | cons root rest ih =>
    have hs := storedLocalLayoutStep_cost F B input marked tops root state
    have hi := ih (storedLocalLayoutStep F B input marked tops root state).val
    simp only [storedLocalLayoutLoop,Comp.bind_cost',List.length_cons,List.map_cons,List.sum_cons]
    omega

noncomputable def buildStoredLocalLayoutArray {k : ℕ} (F : RootedForest k) (B : ℕ) (hB : 0<B)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v}) :
    Comp {state : StoredLocalLayoutState k B //
      ∀ u,IsUnmarkedComponentTop F B u → StoredLocalGroupCorrect F B u state} := by
  let initial : StoredLocalLayoutState k B := {
    indices := fun _ => 0
    indices_bound := fun _ => hB
    codes := fun _ => ⟨0,by positivity⟩
    inverse := fun _ => #[] }
  let allocated := Comp.emitN .arrayWrite (3*(k+1)) initial
  let run := storedLocalLayoutLoop F B input marked tops (List.finRange (k+1)) allocated.val
  have hr := storedLocalLayoutLoop_correct F B input marked tops (List.finRange (k+1)) allocated.val
    (by intro u hu hn;exact False.elim (hn (List.mem_finRange u)))
  exact {val := ⟨run.val,hr⟩,trace := allocated.trace++run.trace}

theorem buildStoredLocalLayoutArray_cost {k : ℕ} (F : RootedForest k) (B : ℕ) (hB : 0<B)
    (input : StoredUnmarkedInput F B)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v}) :
    (buildStoredLocalLayoutArray F B hB input marked tops).cost≤42*(k+1) := by
  let initial : StoredLocalLayoutState k B := {
    indices := fun _ => 0
    indices_bound := fun _ => hB
    codes := fun _ => ⟨0,by positivity⟩
    inverse := fun _ => #[] }
  have hr := storedLocalLayoutLoop_cost F B input marked tops (List.finRange (k+1)) initial
  have hs : ((List.finRange (k+1)).map (fun u =>
      if IsUnmarkedComponentTop F B u then (unmarkedPreorder F B u).length else 0)).sum≤k+1 := by
    rw [sumVertexWeights_eq_finite_sum _ (List.nodup_finRange _)]
    have hall : (List.finRange (k+1)).toFinset=Finset.univ := by ext v;simp
    rw [hall]
    simp only [Finset.sum_ite,Finset.sum_const_zero,Nat.add_zero]
    simpa only [unmarkedComponentTopSet,IsUnmarkedComponentTop] using sum_unmarkedComponentSizes_le F B
  simp only [List.length_finRange] at hr
  unfold buildStoredLocalLayoutArray
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change 3*(k+1)+(storedLocalLayoutLoop F B input marked tops (List.finRange (k+1)) initial).cost≤_
  omega

def StoredLocalLayoutState.localIndex {k B : ℕ} (state : StoredLocalLayoutState k B)
    (v : Fin (k+1)) : Fin B := ⟨state.indices v,state.indices_bound v⟩

def StoredLocalLayoutState.localToGlobal {k B : ℕ} (state : StoredLocalLayoutState k B)
    (u : Fin (k+1)) (i : Fin B) : Fin (k+1) :=
  if hi : i.val<(state.inverse u).size then (state.inverse u)[i.val] else Fin.last k

theorem queriedComponent_isTop {k : ℕ} (F : RootedForest k) (B : ℕ)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (u : Fin (k+1)) (ha : ∃ v,marked.val v=false ∧ tops.val v=u) :
    IsUnmarkedComponentTop F B u := by
  obtain ⟨v,hv,he⟩ := ha
  have hv' : isMarked F B v=false := (marked.property v).symm.trans hv
  have hu : u=compTop F B v := he.symm.trans (tops.property v)
  rw [hu]
  exact ⟨(compTop_spec F B v hv').1,componentTop_fixed F B v hv'⟩

theorem storedLocalIndex_correct {k : ℕ} (F : RootedForest k) (B : ℕ)
    (marked : {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v})
    (tops : {table : Fin (k+1) → Fin (k+1) // ∀ v,table v=compTop F B v})
    (layout : {state : StoredLocalLayoutState k B //
      ∀ u,IsUnmarkedComponentTop F B u → StoredLocalGroupCorrect F B u state})
    (v : Fin (k+1)) (hv : marked.val v=false) :
    ∃ hi : (layout.val.localIndex v).val<(unmarkedPreorder F B (tops.val v)).length,
      (unmarkedPreorder F B (tops.val v))[(layout.val.localIndex v).val]'hi=v := by
  have hu := queriedComponent_isTop F B marked tops (tops.val v) ⟨v,hv,rfl⟩
  have hgroup := layout.property (tops.val v) hu
  have hm : v∈unmarkedPreorder F B (tops.val v) := by
    rw [tops.property]
    exact (compTop_spec F B v ((marked.property v).symm.trans hv)).2.2.2
  exact hgroup.2.2 v hm

theorem storedLocalToGlobal_correct {k : ℕ} (F : RootedForest k) (B : ℕ)
    (layout : {state : StoredLocalLayoutState k B //
      ∀ u,IsUnmarkedComponentTop F B u → StoredLocalGroupCorrect F B u state})
    (u : Fin (k+1)) (hu : IsUnmarkedComponentTop F B u) (i : Fin B)
    (hi : i.val<(unmarkedPreorder F B u).length) :
    layout.val.localToGlobal u i=(unmarkedPreorder F B u)[i.val]'hi := by
  have he := (layout.property u hu).2.1
  have hl := congrArg List.length he
  simp only [Array.length_toList] at hl
  have hi' : i.val<(layout.val.inverse u).size := by omega
  rw [StoredLocalLayoutState.localToGlobal,dif_pos hi']
  have hg := congrArg (fun xs : List (Fin (k+1)) => xs[i.val]?) he
  simp only [Array.getElem?_toList,Array.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hi,Option.some.injEq] at hg
  exact hg

end SSSP.Primitives
