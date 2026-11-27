import SSSP.Primitives.RetainedTraversalRootCost

/-! Scan source IDs once, sharing all current columns and the queue across
components. Cursor arithmetic, root visits, control and recursive calls are
part of the actual trace. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.RetainedTraversalState
open SSSP.Model
variable {capacity handles nodes : ℕ} {G : Multigraph} {prior : List (ScalarSpan capacity)}
    {layout : RetainedTraversalLayout capacity G.n prior}

noncomputable def sweepRoots (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ G.n) (state : RetainedTraversalState G layout) :
    Comp (RetainedTraversalState G layout) :=
  (Comp.wordLt position input.nWord).bindCertified fun tested comparison=>
  (Comp.branchValue tested).bindCertified fun selected selection=>
    if active : selected=true then
      have indexBound : position < G.n :=by
        have equal : selected=decide (position < input.nWord) :=selection.trans comparison
        rw [equal] at active
        simpa only [input.nWord_eq] using of_decide_eq_true active
      (Comp.wordAdd position 1).bindCertified fun advanced same=>
        have nextBound : advanced ≤ G.n :=by rw [same];change position+1 ≤ G.n;omega
        Comp.bind (Comp.invoke fun _=>state.visitRoot input buckets count_eq node_eq eligible ⟨position,indexBound⟩) fun next=>
          Comp.bind (Comp.emit .call ()) fun _=>sweepRoots input buckets count_eq node_eq eligible advanced nextBound next
    else Comp.pure state
termination_by G.n-position
decreasing_by
  rw [same]
  change G.n-(position+1) < G.n-position
  omega

 theorem sweepRoots_cost_amortized (input : ReadonlyGraphInput capacity G layout.live)
    (buckets : RetainedHandleBuckets capacity handles nodes layout.live)
    (count_eq : handles=2*G.m) (node_eq : nodes=G.n)
    (eligible : Fin G.n→Fin G.n→Fin G.m→Comp Bool)
    (position : ℕ) (bounded : position ≤ G.n) (state : RetainedTraversalState G layout)
    (B : ℕ) (bound : ∀u v e,(eligible u v e).cost ≤ B) :
    (sweepRoots input buckets count_eq node_eq eligible position bounded state).cost+
      pendingWork buckets node_eq B
        (sweepRoots input buckets count_eq node_eq eligible position bounded state).val ≤
      pendingWork buckets node_eq B state+38*(G.n-position)+2 :=by
  rw [sweepRoots]
  simp only [Comp.bindCertified_cost,Comp.bindCertified_val,Comp.wordLt_cost,Comp.wordLt_val,
    Comp.branchValue_cost,Comp.branchValue_val,input.nWord_eq]
  by_cases active : position < G.n
  · let vertex : Fin G.n:=⟨position,active⟩
    let visited:=state.visitRoot input buckets count_eq node_eq eligible vertex
    have hv:=visitRoot_cost_amortized input buckets count_eq node_eq eligible state vertex B bound
    have nextBound : position+1 ≤ G.n :=by omega
    have rest:=sweepRoots_cost_amortized input buckets count_eq node_eq eligible (position+1) nextBound visited.val B bound
    have remaining : G.n-position=G.n-(position+1)+1 :=by omega
    simp only [active,decide_true,↓reduceDIte,Comp.bindCertified_cost,Comp.bindCertified_val,
      Comp.wordAdd_cost,Comp.wordAdd_val,Comp.bind_cost',Comp.bind_val',Comp.invoke_cost,Comp.invoke_val,Comp.emit_cost]
    change (1+(1+(1+((1+visited.cost)+(1+
      (sweepRoots input buckets count_eq node_eq eligible (position+1) nextBound visited.val).cost)))))+
        pendingWork buckets node_eq B
          (sweepRoots input buckets count_eq node_eq eligible (position+1) nextBound visited.val).val ≤ _
    change visited.cost+pendingWork buckets node_eq B visited.val ≤ _ at hv
    rw [remaining]
    omega
  · simp only [active,decide_false,Bool.false_eq_true,↓reduceDIte,Comp.pure_cost,Comp.pure_val]
    omega
termination_by G.n-position
decreasing_by omega
end SSSP.Primitives.RetainedTraversalState
