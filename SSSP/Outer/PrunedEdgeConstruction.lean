import SSSP.Outer.OuterPrunedGraph

/-! Actual comparison--addition radial deletion scan. Owner coordinates and detour
lengths are supplied as the input arrays of this stage. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

noncomputable def testOuterPrunedEdge (e : Fin G.m) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (isOuterMacro D cert e)) fun macroFlag =>
    Comp.bind (Comp.emit .branch macroFlag) fun isMacro =>
      if isMacro then Comp.pure true else
        Comp.bind (Comp.realAdd (J D cert (G.u e)) (J D cert (G.v e))) fun sum =>
          Comp.bind (Comp.realAdd sum (dEdge D cert e)) fun bound =>
            Comp.realLe (G.w e) bound

@[simp] theorem testOuterPrunedEdge_val (e : Fin G.m) :
    (testOuterPrunedEdge D cert e).val = keepOuterPrunedEdge D cert e := by
  unfold testOuterPrunedEdge keepOuterPrunedEdge
  simp only [Comp.bind_val', Comp.emit_val, Comp.pure_val, Comp.realAdd_val, Comp.realLe]
  cases isOuterMacro D cert e <;> simp <;> rfl

theorem testOuterPrunedEdge_cost (e : Fin G.m) : (testOuterPrunedEdge D cert e).cost ≤ 5 := by
  unfold testOuterPrunedEdge
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  cases h : isOuterMacro D cert e <;>
    simp [h, Comp.bind_cost', Comp.pure_cost, Comp.realAdd_cost, Comp.realLe_cost]

noncomputable def scanOuterPrunedEdges : List (Fin G.m) → Comp (List (Fin G.m))
  | [] => Comp.pure []
  | e :: es => Comp.bind (testOuterPrunedEdge D cert e) fun keep =>
      Comp.bind (Comp.emit .branch keep) fun keep' =>
        Comp.bind (scanOuterPrunedEdges es) fun tail =>
          if keep' then Comp.emit .arrayWrite (e :: tail) else Comp.pure tail

@[simp] theorem scanOuterPrunedEdges_val (es : List (Fin G.m)) :
    (scanOuterPrunedEdges D cert es).val = es.filter (keepOuterPrunedEdge D cert) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [scanOuterPrunedEdges, Comp.bind_val', Comp.emit_val, testOuterPrunedEdge_val]
    cases h : keepOuterPrunedEdge D cert e <;> simp [h, ih]

theorem scanOuterPrunedEdges_cost (es : List (Fin G.m)) :
    (scanOuterPrunedEdges D cert es).cost ≤ 7 * es.length := by
  induction es with
  | nil => simp [scanOuterPrunedEdges]
  | cons e es ih =>
    have he := testOuterPrunedEdge_cost D cert e
    simp only [scanOuterPrunedEdges, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases h : (testOuterPrunedEdge D cert e).val <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, Comp.emit_cost, Comp.pure_cost] <;> omega

noncomputable def buildOuterPrunedEdges :
    Comp { edges : List (Fin G.m) // edges = outerPrunedEdgeList D cert } :=
  let result := scanOuterPrunedEdges D cert (List.finRange G.m)
  { val := ⟨result.val, scanOuterPrunedEdges_val D cert _⟩
    trace := result.trace }

@[simp] theorem buildOuterPrunedEdges_cost :
    (buildOuterPrunedEdges D cert).cost ≤ 7 * G.m := by
  exact (scanOuterPrunedEdges_cost D cert (List.finRange G.m)).trans (by simp)

/-- Build the graph from the actual retained edge array. Proofs identify it with
its semantic specification, while endpoints and weights index the returned array. -/
noncomputable def outerGraphFromEdges (edges : List (Fin G.m))
    (heq : edges = outerPrunedEdgeList D cert) (hmst : T.IsMST) : PosGraph := by
  classical
  let graph : Multigraph :=
    { n := G.n
      m := edges.length
      u := fun i => G.u edges[i.val]
      v := fun i => G.v edges[i.val]
      w := fun i => G.w edges[i.val]
      w_nonneg := fun i => G.w_nonneg _
      adj := fun x => (List.finRange edges.length).filter fun i =>
        decide (G.u edges[i.val] = x ∨ G.v edges[i.val] = x)
      adj_mem := fun _ _ => by simp
      adj_nodup := fun _ => (List.nodup_finRange _).filter _
      adj_sum_len := by
        subst edges
        exact (outerPrunedMultigraph D cert).adj_sum_len }
  have hgraph : graph = (outerPrunedGraph D cert hmst).toMultigraph := by
    subst edges
    rfl
  exact
    { toMultigraph := graph
      n_pos := G.n_pos
      w_pos := fun i => G.w_pos _
      connected := by rw [hgraph]; exact (outerPrunedGraph D cert hmst).connected }

@[simp] theorem outerGraphFromEdges_eq (edges : List (Fin G.m))
    (heq : edges = outerPrunedEdgeList D cert) (hmst : T.IsMST) :
    outerGraphFromEdges D cert edges heq hmst = outerPrunedGraph D cert hmst := by
  subst edges
  rfl

end SSSP.Outer
