import SSSP.Local.RuntimeTreeBlockMembers

/-! One global inverse table for all block-member arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

def writeRuntimeMemberPositions {n : ℕ} :
    List (Fin n) → ℕ → (Fin n → Option ℕ) → Comp (Fin n → Option ℕ)
  | [], _, cache => Comp.pure cache
  | v::rest, position, cache =>
    Comp.bind (Comp.emit .arrayWrite (Function.update cache v (some position))) fun next =>
      writeRuntimeMemberPositions rest (position+1) next

theorem writeRuntimeMemberPositions_cost {n : ℕ}
    (xs : List (Fin n)) (position : ℕ) (cache : Fin n → Option ℕ) :
    (writeRuntimeMemberPositions xs position cache).cost=xs.length := by
  induction xs generalizing position cache with
  | nil => rfl
  | cons v rest ih => simp only [writeRuntimeMemberPositions,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons];omega

theorem writeRuntimeMemberPositions_present {n : ℕ}
    (xs : List (Fin n)) (position : ℕ) (cache : Fin n → Option ℕ) (v : Fin n)
    (hv : v∈xs ∨ (cache v).isSome=true) :
    ((writeRuntimeMemberPositions xs position cache).val v).isSome=true := by
  induction xs generalizing position cache with
  | nil => rcases hv with hv | hv; cases hv; exact hv
  | cons x rest ih =>
    simp only [writeRuntimeMemberPositions,Comp.bind_val',Comp.emit_val]
    apply ih
    by_cases he : v=x
    · right;subst x;simp only [Function.update_self,Option.isSome_some]
    · rcases hv with hv | hv
      · exact Or.inl ((List.mem_cons.mp hv).resolve_left he)
      · right;rwa [Function.update_of_ne he]

theorem writeRuntimeMemberPositions_valid {n : ℕ}
    (xs : List (Fin n)) (position : ℕ) (cache : Fin n → Option ℕ)
    (valid : Fin n → ℕ → Prop)
    (hcache : ∀v p,cache v=some p → valid v p)
    (hxs : ∀i : Fin xs.length,valid xs[i.val] (position+i.val)) :
    ∀v p,(writeRuntimeMemberPositions xs position cache).val v=some p → valid v p := by
  induction xs generalizing position cache with
  | nil => exact hcache
  | cons x rest ih =>
    simp only [writeRuntimeMemberPositions,Comp.bind_val',Comp.emit_val]
    apply ih
    · intro v p hp
      by_cases he : v=x
      · subst v
        rw [Function.update_self] at hp
        cases hp
        simpa only [Nat.add_zero,List.getElem_cons_zero] using hxs ⟨0,by simp⟩
      · rw [Function.update_of_ne he] at hp
        exact hcache v p hp
    · intro i
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        hxs ⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩

def populateRuntimeMemberPositions {n b : ℕ} (members : Fin b → Array (Fin n)) :
    List (Fin b) → (Fin n → Option ℕ) → Comp (Fin n → Option ℕ)
  | [], cache => Comp.pure cache
  | B::rest, cache =>
    Comp.bind (Comp.emit .arrayRead (members B)) fun row =>
    Comp.bind (writeRuntimeMemberPositions row.toList 0 cache) fun next =>
      populateRuntimeMemberPositions members rest next

theorem populateRuntimeMemberPositions_cost {n b : ℕ} (members : Fin b → Array (Fin n))
    (todo : List (Fin b)) (cache : Fin n → Option ℕ) :
    (populateRuntimeMemberPositions members todo cache).cost =
      todo.length+(todo.map (fun B => (members B).size)).sum := by
  induction todo generalizing cache with
  | nil => rfl
  | cons B rest ih =>
    simp only [populateRuntimeMemberPositions,Comp.bind_cost',Comp.bind_val',Comp.emit_val,
      Comp.emit_cost,writeRuntimeMemberPositions_cost,Array.length_toList,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem populateRuntimeMemberPositions_present {n b : ℕ} (members : Fin b → Array (Fin n))
    (todo : List (Fin b)) (cache : Fin n → Option ℕ) (v : Fin n)
    (hv : (∃B∈todo,v∈(members B).toList) ∨ (cache v).isSome=true) :
    ((populateRuntimeMemberPositions members todo cache).val v).isSome=true := by
  induction todo generalizing cache with
  | nil => rcases hv with ⟨B,hB,_⟩ | hv;cases hB;exact hv
  | cons B rest ih =>
    simp only [populateRuntimeMemberPositions,Comp.bind_val',Comp.emit_val]
    apply ih
    rcases hv with ⟨C,hC,hv⟩ | hv
    · rcases List.mem_cons.mp hC with rfl | hC
      · right;exact writeRuntimeMemberPositions_present _ _ _ v (Or.inl hv)
      · left;exact ⟨C,hC,hv⟩
    · right;exact writeRuntimeMemberPositions_present _ _ _ v (Or.inr hv)

def RuntimePositionValid {n b : ℕ} (block : Fin n → Fin b) (members : Fin b → Array (Fin n))
    (v : Fin n) (p : ℕ) : Prop := ∃hp : p<(members (block v)).size,(members (block v))[p]=v

theorem populateRuntimeMemberPositions_valid {n b : ℕ} (block : Fin n → Fin b)
    (members : Fin b → Array (Fin n))
    (hmember : ∀B v,v∈(members B).toList → block v=B)
    (todo : List (Fin b)) (cache : Fin n → Option ℕ)
    (hcache : ∀v p,cache v=some p → RuntimePositionValid block members v p) :
    ∀v p,(populateRuntimeMemberPositions members todo cache).val v=some p →
      RuntimePositionValid block members v p := by
  induction todo generalizing cache with
  | nil => exact hcache
  | cons B rest ih =>
    simp only [populateRuntimeMemberPositions,Comp.bind_val',Comp.emit_val]
    apply ih
    apply writeRuntimeMemberPositions_valid _ _ _ _ hcache
    intro i
    have hb : block ((members B).toList[i.val])=B := hmember B _ (List.getElem_mem i.isLt)
    unfold RuntimePositionValid
    simp only [Nat.zero_add,hb]
    exact ⟨by simpa only [Array.length_toList] using i.isLt,by simp only [Array.getElem_toList]⟩

structure RuntimeMemberIndex {n b : ℕ} (block : Fin n → Fin b) (members : Fin b → Array (Fin n)) where
  position : Fin n → ℕ
  valid : ∀v,RuntimePositionValid block members v (position v)

def buildRuntimeMemberIndex {n b : ℕ} (block : Fin n → Fin b) (members : Fin b → Array (Fin n))
    (hmember : ∀B v,v∈(members B).toList ↔ block v=B) : Comp (RuntimeMemberIndex block members) := by
  let initial := Comp.emitN .arrayWrite n (fun _ : Fin n => (none : Option ℕ))
  let run := populateRuntimeMemberPositions members (List.finRange b) initial.val
  have hpresent : ∀v,(run.val v).isSome=true := by
    intro v
    exact populateRuntimeMemberPositions_present members (List.finRange b) initial.val v
      (Or.inl ⟨block v,List.mem_finRange _,(hmember _ _).mpr rfl⟩)
  have hvalid := populateRuntimeMemberPositions_valid block members (fun B v h => (hmember B v).mp h)
    (List.finRange b) initial.val (by intro v p hp;cases hp)
  exact {val := {
    position := fun v => (run.val v).get (hpresent v)
    valid := fun v => hvalid v _ (Option.some_get (hpresent v)).symm },trace := initial.trace++run.trace}

theorem buildRuntimeMemberIndex_cost {n b : ℕ} (block : Fin n → Fin b) (members : Fin b → Array (Fin n))
    (hmember : ∀B v,v∈(members B).toList ↔ block v=B) :
    (buildRuntimeMemberIndex block members hmember).cost =
      n+b+((List.finRange b).map (fun B => (members B).size)).sum := by
  unfold buildRuntimeMemberIndex
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change n+(populateRuntimeMemberPositions members _ _).cost = _
  rw [populateRuntimeMemberPositions_cost,List.length_finRange]
  omega

end SSSP.Local
