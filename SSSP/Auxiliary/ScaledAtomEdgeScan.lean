import SSSP.Auxiliary.PreprocessingEdgeScan
import SSSP.Primitives.ScaledRegisters

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

noncomputable def maximumRegister {shift : ℕ} (a b : DyadicRegister shift) : Comp (DyadicRegister shift) :=
  Comp.bind (DyadicRegister.le a b) fun first =>
    Comp.bind (Comp.emit .branch first) fun choose => Comp.pure (if choose then b else a)

@[simp] theorem maximumRegister_denote {shift : ℕ} (a b : DyadicRegister shift) :
    (maximumRegister a b).val.denote = max a.denote b.denote := by
  by_cases h : a.denote ≤ b.denote
  · have hb := (DyadicRegister.le_val a b).mpr h
    simp [maximumRegister,Comp.bind_val',Comp.emit_val,Comp.pure_val,hb,max_eq_right h]
  · have hb : (DyadicRegister.le a b).val = false :=
      Bool.eq_false_iff.mpr (fun hh => h ((DyadicRegister.le_val a b).mp hh))
    simp [maximumRegister,Comp.bind_val',Comp.emit_val,Comp.pure_val,hb,max_eq_left (le_of_not_ge h)]

@[simp] theorem maximumRegister_cost {shift : ℕ} (a b : DyadicRegister shift) :
    (maximumRegister a b).cost = 2 := by
  simp [maximumRegister,Comp.bind_cost',DyadicRegister.le_cost,Comp.emit_cost,Comp.pure_cost]

noncomputable def testScaledAtomEdge {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (width : Fin n → DyadicRegister 7)
    (e : Fin m) : Comp Bool :=
  Comp.bind (preprocessingNonrootEnds root src dst e) fun ends =>
    Comp.bind (Comp.emit .branch ends.2.2) fun nonroot =>
      if nonroot then
        Comp.bind (Comp.emitN .arrayRead 3 (width ends.1,width ends.2.1,weight e)) fun values =>
          Comp.bind (DyadicRegister.encode 7 values.2.2) fun edgeWeight =>
            Comp.bind (maximumRegister values.1 values.2.1) fun larger =>
              Comp.bind (DyadicRegister.double larger) fun twice => DyadicRegister.lt edgeWeight twice
      else Comp.pure false

@[simp] theorem testScaledAtomEdge_val {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (width : Fin n → DyadicRegister 7)
    (e : Fin m) :
    (testScaledAtomEdge root src dst weight width e).val = true ↔
      src e ≠ root ∧ dst e ≠ root ∧
        weight e < 2 * max (width (src e)).denote (width (dst e)).denote := by
  simp only [testScaledAtomEdge,Comp.bind_val',preprocessingNonrootEnds_val,Comp.emit_val]
  by_cases h : src e ≠ root ∧ dst e ≠ root
  · simp [h,Comp.bind_val',Comp.emitN_val,DyadicRegister.lt_val,DyadicRegister.double_denote,
      maximumRegister_denote,DyadicRegister.encode_denote]
  · simp [h] <;> tauto

theorem testScaledAtomEdge_cost {n m : ℕ} (root : Fin n)
    (src dst : Fin m → Fin n) (weight : Fin m → ℝ) (width : Fin n → DyadicRegister 7)
    (e : Fin m) : (testScaledAtomEdge root src dst weight width e).cost ≤ 52 := by
  unfold testScaledAtomEdge
  simp only [Comp.bind_cost',preprocessingNonrootEnds_cost,Comp.emit_cost,Comp.emit_val]
  cases (preprocessingNonrootEnds root src dst e).val.2.2 <;>
    simp [Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,DyadicRegister.encode_cost,
      maximumRegister_cost,DyadicRegister.double_cost,DyadicRegister.lt_cost,Comp.pure_cost]

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

noncomputable def buildScaledAtomEdges (width : Fin (auxGraph D cert).n → DyadicRegister 7)
    (hw : ∀ v, v ≠ auxRoot D cert → (width v).denote = qVal D cert v) :
    Comp {edges : List (Fin (auxGraph D cert).m) // edges.Nodup ∧
      edges.toFinset = atomEdgeSet D cert} := by
  let test := testScaledAtomEdge (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v (auxGraph D cert).w width
  let run := scanPreprocessingEdges test (List.finRange (auxGraph D cert).m)
  have ht : ∀ e, (test e).val = true ↔ isAtomEdge D cert e := by
    intro e
    rw [testScaledAtomEdge_val]
    by_cases hu : (auxGraph D cert).u e = auxRoot D cert
    · simp [hu,isAtomEdge]
    by_cases hv : (auxGraph D cert).v e = auxRoot D cert
    · simp [hv,isAtomEdge]
    simp only [hu,hv,not_false_eq_true,true_and,hw _ hu,hw _ hv,isAtomEdge]
  have hv := scanPreprocessingEdges_val test (List.finRange (auxGraph D cert).m)
  have hs : run.val.toFinset = atomEdgeSet D cert := by
    ext e
    simp only [List.mem_toFinset,run,hv,List.mem_filter,List.mem_finRange,true_and,ht,
      atomEdgeSet,Finset.mem_filter,Finset.mem_univ]
  exact { val := ⟨run.val,by rw [hv]; exact (List.nodup_finRange _).filter _,hs⟩
          trace := run.trace }

theorem buildScaledAtomEdges_cost (width : Fin (auxGraph D cert).n → DyadicRegister 7)
    (hw : ∀ v, v ≠ auxRoot D cert → (width v).denote = qVal D cert v) :
    (buildScaledAtomEdges D cert width hw).cost ≤ 54 * (auxGraph D cert).m := by
  exact (scanPreprocessingEdges_cost _ _ 52
    (testScaledAtomEdge_cost (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v (auxGraph D cert).w width)).trans
      (by simp)

end SSSP.Auxiliary
