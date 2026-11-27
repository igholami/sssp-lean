import SSSP.Auxiliary.RadiusClassification
import SSSP.Auxiliary.AuxAtoms

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

noncomputable def scanPreprocessingEdges {m : ℕ} (test : Fin m → Comp Bool) :
    List (Fin m) → Comp (List (Fin m))
  | [] => Comp.pure []
  | e :: es => Comp.bind (test e) fun keep =>
      Comp.bind (Comp.emit .branch keep) fun take =>
        Comp.bind (scanPreprocessingEdges test es) fun tail =>
          if take then Comp.emit .arrayWrite (e :: tail) else Comp.pure tail

@[simp] theorem scanPreprocessingEdges_val {m : ℕ} (test : Fin m → Comp Bool)
    (es : List (Fin m)) :
    (scanPreprocessingEdges test es).val = es.filter (fun e => (test e).val) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [scanPreprocessingEdges,Comp.bind_val',Comp.emit_val,ih]
    cases h : (test e).val <;> simp [h]

theorem scanPreprocessingEdges_cost {m : ℕ} (test : Fin m → Comp Bool)
    (es : List (Fin m)) (C : ℕ) (hc : ∀ e, (test e).cost ≤ C) :
    (scanPreprocessingEdges test es).cost ≤ (C + 2) * es.length := by
  induction es with
  | nil => simp [scanPreprocessingEdges]
  | cons e es ih =>
    have h := hc e
    simp only [scanPreprocessingEdges,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases hk : (test e).val <;>
      simp only [hk,Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost,List.length_cons,Nat.mul_add,Nat.mul_one] <;> omega

noncomputable def preprocessingNonrootEnds {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (e : Fin m) : Comp (Fin n × Fin n × Bool) :=
  Comp.bind (Comp.emitN .arrayRead 2 (src e,dst e)) fun ends =>
    Comp.bind (Comp.emit .wordCmp (decide (ends.1 ≠ root))) fun first =>
      Comp.bind (Comp.emit .wordCmp (decide (ends.2 ≠ root))) fun second =>
        Comp.bind (Comp.emit .wordBit (first && second)) fun both =>
          Comp.pure (ends.1,ends.2,both)

@[simp] theorem preprocessingNonrootEnds_val {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (e : Fin m) :
    (preprocessingNonrootEnds root src dst e).val =
      (src e,dst e,decide (src e ≠ root ∧ dst e ≠ root)) := by
  simp [preprocessingNonrootEnds,Comp.bind_val',Comp.emit_val,Comp.emitN_val,Comp.pure_val]
  rfl

@[simp] theorem preprocessingNonrootEnds_cost {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (e : Fin m) :
    (preprocessingNonrootEnds root src dst e).cost = 5 := by
  simp [preprocessingNonrootEnds,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,Comp.pure_cost]

noncomputable def testGraphPieceEdge {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (lower upper : Fin n → ℝ) (e : Fin m) : Comp Bool :=
  Comp.bind (preprocessingNonrootEnds root src dst e) fun ends =>
    Comp.bind (Comp.emit .branch ends.2.2) fun nonroot =>
      if nonroot then
        Comp.bind (Comp.emitN .arrayRead 4
          (lower ends.1,lower ends.2.1,upper ends.1,upper ends.2.1)) fun values =>
          Comp.bind (Comp.doubleReal 4 values.2.2.1) fun firstUpper =>
            Comp.bind (Comp.doubleReal 4 values.2.2.2) fun secondUpper =>
              Comp.bind (Comp.realLe values.2.1 firstUpper) fun first =>
                Comp.bind (Comp.realLe values.1 secondUpper) fun second =>
                  Comp.emit .wordBit (first && second)
      else Comp.pure false

@[simp] theorem testGraphPieceEdge_val {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (lower upper : Fin n → ℝ) (e : Fin m) :
    (testGraphPieceEdge root src dst lower upper e).val = true ↔
      src e ≠ root ∧ dst e ≠ root ∧ lower (dst e) ≤ 16 * upper (src e) ∧
        lower (src e) ≤ 16 * upper (dst e) := by
  simp only [testGraphPieceEdge,Comp.bind_val',preprocessingNonrootEnds_val,Comp.emit_val]
  by_cases h : src e ≠ root ∧ dst e ≠ root
  · simp [h,Comp.bind_val',Comp.emitN_val,Comp.doubleReal_val,Comp.realLe,Comp.emit_val] <;> norm_num
  · simp [h] <;> tauto

theorem testGraphPieceEdge_cost {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (lower upper : Fin n → ℝ) (e : Fin m) :
    (testGraphPieceEdge root src dst lower upper e).cost ≤ 57 := by
  unfold testGraphPieceEdge
  simp only [Comp.bind_cost',preprocessingNonrootEnds_cost,Comp.emit_cost,Comp.emit_val]
  cases (preprocessingNonrootEnds root src dst e).val.2.2 <;>
    simp [Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,Comp.doubleReal_cost,Comp.realLe_cost,Comp.pure_cost]

noncomputable def testAtomEdge {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (width : Fin n → ℝ)
    (e : Fin m) : Comp Bool :=
  Comp.bind (preprocessingNonrootEnds root src dst e) fun ends =>
    Comp.bind (Comp.emit .branch ends.2.2) fun nonroot =>
      if nonroot then
        Comp.bind (Comp.emitN .arrayRead 3 (width ends.1,width ends.2.1,weight e)) fun values =>
          Comp.bind (Comp.realMax values.1 values.2.1) fun larger =>
            Comp.bind (Comp.realAdd larger larger) fun twice => Comp.realLt values.2.2 twice
      else Comp.pure false

@[simp] theorem testAtomEdge_val {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (width : Fin n → ℝ)
    (e : Fin m) :
    (testAtomEdge root src dst weight width e).val = true ↔
      src e ≠ root ∧ dst e ≠ root ∧ weight e < 2 * max (width (src e)) (width (dst e)) := by
  have hlt : ∀ a b : ℝ, (Comp.realLt a b).val = true ↔ a < b := by
    intro a b
    unfold Comp.realLt
    simp only [Comp.emit_val,decide_eq_true_eq]
  simp only [testAtomEdge,Comp.bind_val',preprocessingNonrootEnds_val,Comp.emit_val]
  by_cases h : src e ≠ root ∧ dst e ≠ root
  · simp [h,Comp.bind_val',Comp.emitN_val,Comp.realMax_val,Comp.realAdd_val,hlt,two_mul]
  · simp [h] <;> tauto

theorem testAtomEdge_cost {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (width : Fin n → ℝ)
    (e : Fin m) : (testAtomEdge root src dst weight width e).cost ≤ 15 := by
  unfold testAtomEdge
  simp only [Comp.bind_cost',preprocessingNonrootEnds_cost,Comp.emit_cost,Comp.emit_val]
  cases (preprocessingNonrootEnds root src dst e).val.2.2 <;>
    simp [Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,Comp.realMax_cost,Comp.realAdd_cost,Comp.realLt,Comp.pure_cost]

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

noncomputable def buildGraphPieceEdges (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, lower v = auxr D cert v) (hu : ∀ v, upper v = auxR D cert v) :
    Comp {edges : List (Fin (auxGraph D cert).m) // edges.Nodup ∧
      edges.toFinset = graphPieceEdgeSet D cert} := by
  let test := testGraphPieceEdge (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v lower upper
  let run := scanPreprocessingEdges test (List.finRange (auxGraph D cert).m)
  have ht : ∀ e, (test e).val = true ↔ isGraphPieceEdge D cert e := by
    intro e
    rw [testGraphPieceEdge_val]
    simp only [hl,hu,isGraphPieceEdge,rangesOverlap]
  have hv := scanPreprocessingEdges_val test (List.finRange (auxGraph D cert).m)
  have hs : run.val.toFinset = graphPieceEdgeSet D cert := by
    ext e
    simp only [List.mem_toFinset,run,hv,List.mem_filter,List.mem_finRange,true_and,ht,
      graphPieceEdgeSet,Finset.mem_filter,Finset.mem_univ]
  exact { val := ⟨run.val,by rw [hv]; exact (List.nodup_finRange _).filter _,hs⟩
          trace := run.trace }

theorem buildGraphPieceEdges_cost (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, lower v = auxr D cert v) (hu : ∀ v, upper v = auxR D cert v) :
    (buildGraphPieceEdges D cert lower upper hl hu).cost ≤ 59 * (auxGraph D cert).m := by
  exact (scanPreprocessingEdges_cost _ _ 57
    (testGraphPieceEdge_cost (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v lower upper)).trans
      (by simp)

noncomputable def buildAtomEdges (width : Fin (auxGraph D cert).n → ℝ)
    (hw : ∀ v, width v = qVal D cert v) :
    Comp {edges : List (Fin (auxGraph D cert).m) // edges.Nodup ∧
      edges.toFinset = atomEdgeSet D cert} := by
  let test := testAtomEdge (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v (auxGraph D cert).w width
  let run := scanPreprocessingEdges test (List.finRange (auxGraph D cert).m)
  have ht : ∀ e, (test e).val = true ↔ isAtomEdge D cert e := by
    intro e
    rw [testAtomEdge_val]
    simp only [hw,isAtomEdge]
  have hv := scanPreprocessingEdges_val test (List.finRange (auxGraph D cert).m)
  have hs : run.val.toFinset = atomEdgeSet D cert := by
    ext e
    simp only [List.mem_toFinset,run,hv,List.mem_filter,List.mem_finRange,true_and,ht,
      atomEdgeSet,Finset.mem_filter,Finset.mem_univ]
  exact { val := ⟨run.val,by rw [hv]; exact (List.nodup_finRange _).filter _,hs⟩
          trace := run.trace }

theorem buildAtomEdges_cost (width : Fin (auxGraph D cert).n → ℝ)
    (hw : ∀ v, width v = qVal D cert v) :
    (buildAtomEdges D cert width hw).cost ≤ 17 * (auxGraph D cert).m := by
  exact (scanPreprocessingEdges_cost _ _ 15
    (testAtomEdge_cost (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v (auxGraph D cert).w width)).trans
      (by simp)

end SSSP.Auxiliary
