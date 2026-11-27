import SSSP.Model.Graph
import SSSP.Primitives.ParentArcRecovery

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- Equality uses two permitted order comparisons. -/
noncomputable def compareRealEqual (a b : ℝ) : Comp Bool :=
  Comp.bind (Comp.realLe a b) fun ab =>
    Comp.bind (Comp.realLe b a) fun ba => Comp.emit .wordCmp (ab && ba)

@[simp] theorem compareRealEqual_true (a b : ℝ) :
    (compareRealEqual a b).val = true ↔ a = b := by
  simp only [compareRealEqual,Comp.bind_val',Comp.realLe,Comp.emit_val,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h1,h2⟩; exact le_antisymm h1 h2
  · intro h; subst b; exact ⟨le_rfl,le_rfl⟩

@[simp] theorem compareRealEqual_cost (a b : ℝ) : (compareRealEqual a b).cost = 3 := by
  simp [compareRealEqual,Comp.bind_cost',Comp.realLe_cost,Comp.emit_cost]

noncomputable def addTightOrientation {n m : ℕ} (labels : Fin n → ℝ)
    (x y : Fin n) (e : Fin m) (weight : ℝ)
    (arcs : List (Fin n × Fin n × Fin m)) : Comp (List (Fin n × Fin n × Fin m)) :=
  Comp.bind (Comp.emitN .arrayRead 2 (labels x,labels y)) fun distances =>
    Comp.bind (Comp.realAdd distances.1 weight) fun arrival =>
      Comp.bind (compareRealEqual arrival distances.2) fun equal =>
        Comp.bind (Comp.emit .branch equal) fun equal =>
          if equal then Comp.emit .arrayWrite ((x,y,e) :: arcs) else Comp.pure arcs

theorem addTightOrientation_val {n m : ℕ} (labels : Fin n → ℝ)
    (x y : Fin n) (e : Fin m) (weight : ℝ) (arcs : List (Fin n × Fin n × Fin m)) :
    (addTightOrientation labels x y e weight arcs).val =
      if labels x + weight = labels y then (x,y,e) :: arcs else arcs := by
  simp only [addTightOrientation,Comp.bind_val',Comp.emitN_val,Comp.realAdd_val,Comp.emit_val]
  by_cases h : labels x + weight = labels y
  · have he := (compareRealEqual_true _ _).mpr h
    simp [he,h]
  · have he : (compareRealEqual (labels x+weight) (labels y)).val = false := by
      cases he : (compareRealEqual (labels x+weight) (labels y)).val
      · rfl
      · exact False.elim (h ((compareRealEqual_true _ _).mp he))
    simp [he,h]

theorem addTightOrientation_cost {n m : ℕ} (labels : Fin n → ℝ)
    (x y : Fin n) (e : Fin m) (weight : ℝ) (arcs : List (Fin n × Fin n × Fin m)) :
    (addTightOrientation labels x y e weight arcs).cost ≤ 8 := by
  by_cases hp : labels x + weight = labels y <;>
    simp [addTightOrientation,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,
      Comp.realAdd_cost,Comp.realAdd_val,compareRealEqual_cost,compareRealEqual_true,
      Comp.emit_cost,Comp.emit_val,hp]

/-- Scan each physical edge once, retaining its identifier with every tight
direction. The returned list, rather than a semantic adjacency predicate, is
the input to the directed graph constructor. -/
noncomputable def scanTightEdges (G : Multigraph) (labels : Fin G.n → ℝ) :
    List (Fin G.m) → Comp (List (Fin G.n × Fin G.n × Fin G.m))
  | [] => Comp.pure []
  | e :: es => Comp.bind (scanTightEdges G labels es) fun arcs =>
      Comp.bind (Comp.emitN .arrayRead 3 (G.u e,G.v e,G.w e)) fun edge =>
        Comp.bind (addTightOrientation labels edge.1 edge.2.1 e edge.2.2 arcs) fun forward =>
          addTightOrientation labels edge.2.1 edge.1 e edge.2.2 forward

theorem scanTightEdges_cost (G : Multigraph) (labels : Fin G.n → ℝ)
    (es : List (Fin G.m)) : (scanTightEdges G labels es).cost ≤ 19*es.length := by
  induction es with
  | nil => simp [scanTightEdges]
  | cons e es ih =>
    have h1 := addTightOrientation_cost labels (G.u e) (G.v e) e (G.w e)
      (scanTightEdges G labels es).val
    have h2 := addTightOrientation_cost labels (G.v e) (G.u e) e (G.w e)
      (addTightOrientation labels (G.u e) (G.v e) e (G.w e)
        (scanTightEdges G labels es).val).val
    simp only [scanTightEdges,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,List.length_cons]
    omega

theorem scanTightEdges_length (G : Multigraph) (labels : Fin G.n → ℝ)
    (es : List (Fin G.m)) : (scanTightEdges G labels es).val.length ≤ 2*es.length := by
  induction es with
  | nil => simp [scanTightEdges]
  | cons e es ih =>
    simp only [scanTightEdges,Comp.bind_val',Comp.emitN_val,addTightOrientation_val,List.length_cons]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem scanTightEdges_mem (G : Multigraph) (labels : Fin G.n → ℝ)
    (es : List (Fin G.m)) (x y : Fin G.n) (e : Fin G.m) :
    (x,y,e) ∈ (scanTightEdges G labels es).val ↔
      e ∈ es ∧ G.EdgeStep x y e ∧ labels x + G.w e = labels y := by
  induction es with
  | nil => simp [scanTightEdges]
  | cons f fs ih =>
    simp only [scanTightEdges,Comp.bind_val',Comp.emitN_val,addTightOrientation_val]
    split_ifs <;> simp only [List.mem_cons,ih,Prod.mk.injEq,Multigraph.EdgeStep]
    all_goals constructor
    all_goals intro h
    all_goals first
      | aesop
      | (rcases h with ⟨he,hs,ht⟩; rcases he with rfl | he <;> aesop)

end SSSP.Primitives
