import SSSP.Model.CostModel
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! Dense identifiers and inverse arrays built by an actual counter scan. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure VertexPackingState (n : ℕ) where
  inverse : Array (Fin n)
  index : Fin n → Option ℕ

def vertexPackingStep {n : ℕ} (v : Fin n) (st : VertexPackingState n) : Comp (VertexPackingState n) :=
  Comp.bind (Comp.emit .arrayRead st.inverse.size) fun i =>
  Comp.bind (Comp.emit .arrayWrite (Function.update st.index v (some i))) fun index =>
    Comp.emitN .arrayWrite 2 {inverse := st.inverse.push v,index := index}

@[simp] theorem vertexPackingStep_val {n : ℕ} (v : Fin n) (st : VertexPackingState n) :
    (vertexPackingStep v st).val =
      {inverse := st.inverse.push v,index := Function.update st.index v (some st.inverse.size)} := rfl

@[simp] theorem vertexPackingStep_cost {n : ℕ} (v : Fin n) (st : VertexPackingState n) :
    (vertexPackingStep v st).cost = 4 := rfl

def vertexPackingLoop {n : ℕ} : List (Fin n) → VertexPackingState n → Comp (VertexPackingState n)
  | [], st => Comp.pure st
  | v :: rest, st => Comp.bind (vertexPackingStep v st) (vertexPackingLoop rest)

def vertexPosition {n : ℕ} : ℕ → List (Fin n) → Fin n → Option ℕ
  | _, [], _ => none
  | i, v :: rest, x => if x = v then some i else vertexPosition (i + 1) rest x

theorem vertexPosition_eq_none_iff {n : ℕ} :
    ∀ (vs : List (Fin n)) (i : ℕ) (v : Fin n), vertexPosition i vs v = none ↔ v ∉ vs := by
  intro vs
  induction vs with
  | nil => intro i v; simp [vertexPosition]
  | cons x rest ih =>
    intro i v
    by_cases h : v = x <;> simp [vertexPosition,h,ih]

theorem vertexPackingLoop_inverse {n : ℕ} (vs : List (Fin n)) (st : VertexPackingState n) :
    (vertexPackingLoop vs st).val.inverse.toList = st.inverse.toList ++ vs := by
  induction vs generalizing st with
  | nil => simp [vertexPackingLoop]
  | cons v rest ih =>
    simp only [vertexPackingLoop,Comp.bind_val']
    rw [ih]
    simp [List.append_assoc]

theorem vertexPackingLoop_index {n : ℕ} :
    ∀ (vs : List (Fin n)) (st : VertexPackingState n), vs.Nodup → ∀ v,
      (vertexPackingLoop vs st).val.index v =
        (vertexPosition st.inverse.size vs v).orElse (fun _ => st.index v) := by
  intro vs
  induction vs with
  | nil => intro st hnd v; rfl
  | cons x rest ih =>
    intro st hnd v
    obtain ⟨hnot,hrest⟩ := List.nodup_cons.mp hnd
    simp only [vertexPackingLoop,Comp.bind_val']
    rw [ih _ hrest]
    simp only [vertexPackingStep_val,Array.size_push]
    by_cases h : v = x
    · subst v
      rw [(vertexPosition_eq_none_iff rest (st.inverse.size + 1) x).mpr hnot]
      simp [vertexPosition]
    · simp [vertexPosition,h,Function.update_of_ne h]

theorem vertexPackingLoop_cost {n : ℕ} (vs : List (Fin n)) (st : VertexPackingState n) :
    (vertexPackingLoop vs st).cost = 4 * vs.length := by
  induction vs generalizing st with
  | nil => rfl
  | cons v rest ih =>
    simp only [vertexPackingLoop,Comp.bind_cost',vertexPackingStep_cost,ih,List.length_cons]
    omega

theorem vertexPosition_bounds {n : ℕ} :
    ∀ (vs : List (Fin n)) (i : ℕ) (v : Fin n) (k : ℕ), vertexPosition i vs v = some k →
      i ≤ k ∧ k < i + vs.length := by
  intro vs
  induction vs with
  | nil => intro i v k h; simp [vertexPosition] at h
  | cons x rest ih =>
    intro i v k h
    by_cases hx : v = x
    · have hi : i = k := by simpa only [vertexPosition,hx,↓reduceIte,Option.some.injEq] using h
      subst k
      simp only [List.length_cons]
      omega
    · simp only [vertexPosition,hx,↓reduceIte] at h
      have hb := ih (i + 1) v k h
      simp only [List.length_cons]
      omega

structure PackedVertexData {n : ℕ} (vs : List (Fin n)) where
  inverse : Array (Fin n)
  inverse_eq : inverse.toList = vs
  index : Fin n → Option ℕ
  index_eq : ∀ v, index v = vertexPosition 0 vs v
  index_bound : ∀ v k, index v = some k → k < inverse.size

/-- Reserve vertex-sized arrays, then populate both directions in list order. -/
def packVertices {n : ℕ} (vs : List (Fin n)) (hnd : vs.Nodup) : Comp (PackedVertexData vs) :=
  let initial : VertexPackingState n := {inverse := Array.emptyWithCapacity n,index := fun _ => none}
  let initialRun := Comp.emitN .arrayWrite (2 * n) initial
  let run := vertexPackingLoop vs initialRun.val
  have hinv := vertexPackingLoop_inverse vs initialRun.val
  have hlist : run.val.inverse.toList = vs := by
    simpa [initialRun,initial,run] using hinv
  have hindex : ∀ v, run.val.index v = vertexPosition 0 vs v := by
    intro v
    have h := vertexPackingLoop_index vs initialRun.val hnd v
    simpa [initialRun,initial,run] using h
  have hsize : run.val.inverse.size = vs.length := by
    simpa only [Array.length_toList] using congrArg List.length hlist
  {val := {
    inverse := run.val.inverse
    inverse_eq := hlist
    index := run.val.index
    index_eq := hindex
    index_bound := by
      intro v k hk
      have hz : vertexPosition 0 vs v = some k := (hindex v).symm.trans hk
      have hb := (vertexPosition_bounds vs 0 v k hz).2
      simpa only [Nat.zero_add,hsize] using hb
  },trace := initialRun.trace ++ run.trace}

theorem packVertices_cost {n : ℕ} (vs : List (Fin n)) (hnd : vs.Nodup) :
    (packVertices vs hnd).cost = 2 * n + 4 * vs.length := by
  unfold packVertices
  change (List.replicate (2 * n) Op.arrayWrite ++ _).length = _
  rw [List.length_append,List.length_replicate]
  change 2 * n + (vertexPackingLoop vs _).cost = _
  rw [vertexPackingLoop_cost]


theorem vertexPosition_getElem {n : ℕ} :
    ∀ (vs : List (Fin n)) (i : ℕ) (v : Fin n) (k : ℕ), vertexPosition i vs v = some k →
      vs[k - i]? = some v := by
  intro vs
  induction vs with
  | nil => intro i v k h; simp [vertexPosition] at h
  | cons x rest ih =>
    intro i v k h
    by_cases hx : v = x
    · have hi : i = k := by simpa only [vertexPosition,hx,↓reduceIte,Option.some.injEq] using h
      subst k
      simp [hx]
    · simp only [vertexPosition,hx,↓reduceIte] at h
      have hb := (vertexPosition_bounds rest (i + 1) v k h).1
      have heq : k - i = (k - (i + 1)) + 1 := by omega
      rw [heq,List.getElem?_cons_succ]
      exact ih (i + 1) v k h

namespace PackedVertexData
variable {n : ℕ} {vs : List (Fin n)} (data : PackedVertexData vs)

theorem index_ne_none {v : Fin n} (hv : v ∈ vs) : data.index v ≠ none := by
  rw [data.index_eq]
  intro h
  exact (vertexPosition_eq_none_iff vs 0 v).mp h hv

/-- Obtain the stored dense identifier; the membership certificate rules out
an absent table entry and is erased from execution. -/
def identifier (v : Fin n) (hv : v ∈ vs) : Fin data.inverse.size :=
  let present := Option.isSome_iff_ne_none.mpr (data.index_ne_none hv)
  let k := (data.index v).get present
  ⟨k,data.index_bound v k (Option.some_get present).symm⟩

theorem identifier_eq (v : Fin n) (hv : v ∈ vs) :
    data.index v = some (data.identifier v hv).val := by
  exact (Option.some_get _).symm

theorem inverse_lookup (v : Fin n) (hv : v ∈ vs) :
    data.inverse[(data.identifier v hv).val] = v := by
  have hpos : vertexPosition 0 vs v = some (data.identifier v hv).val :=
    (data.index_eq v).symm.trans (data.identifier_eq v hv)
  have hget := vertexPosition_getElem vs 0 v (data.identifier v hv).val hpos
  simp only [Nat.sub_zero] at hget
  have hlist : data.inverse.toList[(data.identifier v hv).val]? = some v := by
    simpa only [data.inverse_eq] using hget
  rw [Array.getElem?_toList] at hlist
  have hi := (data.identifier v hv).isLt
  simpa only [Array.getElem?_eq_getElem hi,Option.some.injEq] using hlist
end PackedVertexData

/-- Pack one component into a shared, already allocated forward table.
Only this component's entries are written; the inverse array is fresh. -/
def packVerticesInto {n : ℕ} (vs : List (Fin n)) (index : Fin n → Option ℕ) :
    Comp (VertexPackingState n) :=
  vertexPackingLoop vs {inverse := Array.emptyWithCapacity vs.length,index := index}

@[simp] theorem packVerticesInto_cost {n : ℕ} (vs : List (Fin n)) (index : Fin n → Option ℕ) :
    (packVerticesInto vs index).cost = 4 * vs.length := vertexPackingLoop_cost _ _

@[simp] theorem packVerticesInto_inverse {n : ℕ} (vs : List (Fin n)) (index : Fin n → Option ℕ) :
    (packVerticesInto vs index).val.inverse.toList = vs := by
  rw [packVerticesInto,vertexPackingLoop_inverse]
  rfl

theorem packVerticesInto_index {n : ℕ} (vs : List (Fin n)) (index : Fin n → Option ℕ)
    (hnd : vs.Nodup) (v : Fin n) :
    (packVerticesInto vs index).val.index v =
      (vertexPosition 0 vs v).orElse (fun _ => index v) := by
  exact vertexPackingLoop_index _ _ hnd v

theorem packVerticesInto_untouched {n : ℕ} (vs : List (Fin n)) (index : Fin n → Option ℕ)
    (hnd : vs.Nodup) (v : Fin n) (hv : v ∉ vs) :
    (packVerticesInto vs index).val.index v = index v := by
  rw [packVerticesInto_index _ _ hnd v,(vertexPosition_eq_none_iff _ _ _).mpr hv]
  rfl

theorem packVerticesInto_lookup {n : ℕ} (vs : List (Fin n)) (index : Fin n → Option ℕ)
    (hnd : vs.Nodup) (v : Fin n) (hv : v ∈ vs) :
    ∃ k, (packVerticesInto vs index).val.index v = some k ∧
      vs[k]? = some v ∧ k < (packVerticesInto vs index).val.inverse.size := by
  have hpos : vertexPosition 0 vs v ≠ none := by
    intro h
    exact (vertexPosition_eq_none_iff _ _ _).mp h hv
  cases he : vertexPosition 0 vs v with
  | none => exact False.elim (hpos he)
  | some k =>
    refine ⟨k,?_,?_,?_⟩
    · rw [packVerticesInto_index _ _ hnd v,he]
      rfl
    · simpa only [Nat.sub_zero] using vertexPosition_getElem vs 0 v k he
    · have hi := (vertexPosition_bounds vs 0 v k he).2
      have hs := congrArg List.length (packVerticesInto_inverse vs index)
      simp only [Array.length_toList] at hs
      omega

end SSSP.Primitives
