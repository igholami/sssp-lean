import SSSP.Model.Graph
import SSSP.Model.CostModel

namespace SSSP.Primitives
open SSSP.Model

/-- Insert one edge into its endpoint lists, writing a loop only once. -/
def insertIncidence {n m : ℕ} (src dst : Fin m → Fin n)
    (e : Fin m) (adj : Fin n → List (Fin m)) : Comp (Fin n → List (Fin m)) :=
  Comp.bind (Comp.emit .arrayRead (src e)) fun x =>
  Comp.bind (Comp.emit .arrayRead (dst e)) fun y =>
  Comp.bind (Comp.emit .arrayRead (adj x)) fun xs =>
  Comp.bind (Comp.emit .arrayWrite (Function.update adj x (e :: xs))) fun adj1 =>
  Comp.bind (Comp.emit .wordCmp (decide (y = x))) fun loop =>
    if loop then Comp.pure adj1 else
      Comp.bind (Comp.emit .arrayRead (adj1 y)) fun ys =>
        Comp.emit .arrayWrite (Function.update adj1 y (e :: ys))

theorem insertIncidence_val {n m : ℕ} (src dst : Fin m → Fin n)
    (e : Fin m) (adj : Fin n → List (Fin m)) (z : Fin n) :
    (insertIncidence src dst e adj).val z =
      if src e = z ∨ dst e = z then e :: adj z else adj z := by
  unfold insertIncidence
  simp only [Comp.bind_val', Comp.emit_val]
  by_cases hloop : dst e = src e
  · simp only [hloop, decide_true, ↓reduceIte, Comp.pure_val]
    by_cases hx : z = src e
    · subst z; simp
    · simp [Function.update_of_ne hx, Ne.symm hx]
  · simp only [hloop, decide_false, Bool.false_eq_true, ↓reduceIte, Comp.bind_val', Comp.emit_val]
    by_cases hy : z = dst e
    · subst z; simp [hloop]
    · by_cases hx : z = src e
      · subst z; simp [Ne.symm hloop]
      · simp [Function.update_of_ne hy, Function.update_of_ne hx, Ne.symm hy, Ne.symm hx]

theorem insertIncidence_cost {n m : ℕ} (src dst : Fin m → Fin n)
    (e : Fin m) (adj : Fin n → List (Fin m)) :
    (insertIncidence src dst e adj).cost ≤ 7 := by
  by_cases h : dst e = src e <;>
    simp [insertIncidence, h, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.pure_cost]

/-- Build incidence lists by one edge traversal; recursively processing the tail
keeps the output lists in the same order as the input edge list. -/
def buildIncidences {n m : ℕ} (src dst : Fin m → Fin n) :
    List (Fin m) → Comp (Fin n → List (Fin m))
  | [] => Comp.emitN .arrayWrite n (fun _ => [])
  | e :: rest => Comp.bind (buildIncidences src dst rest) (insertIncidence src dst e)

theorem buildIncidences_val {n m : ℕ} (src dst : Fin m → Fin n)
    (edges : List (Fin m)) (z : Fin n) :
    (buildIncidences src dst edges).val z = edges.filter (fun e => decide (src e = z ∨ dst e = z)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildIncidences, Comp.bind_val', insertIncidence_val, ih, List.filter_cons]
    split_ifs <;> simp_all

theorem buildIncidences_cost {n m : ℕ} (src dst : Fin m → Fin n)
    (edges : List (Fin m)) : (buildIncidences src dst edges).cost ≤ n + 7 * edges.length := by
  induction edges with
  | nil => simp [buildIncidences, Comp.emitN_cost]
  | cons e rest ih =>
    have hh := insertIncidence_cost src dst e (buildIncidences src dst rest).val
    simp only [buildIncidences, Comp.bind_cost', List.length_cons]
    omega

end SSSP.Primitives
