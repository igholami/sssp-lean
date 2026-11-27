import SSSP.Outer.StoredNumericPartData

/-! Significant actual MST edges retain their numeric state and part endpoints.
The same records supply aligned global events and unaligned inner events. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (grid : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData grid)

structure StoredNumericSignificantEdge (B : Fin stars.blocks.size) where
  edge : Fin (stars.trees B).data.graph.m
  source : Fin prep.special.size
  target : Fin prep.special.size
  sourcePart : Fin parts.components.size
  targetPart : Fin parts.components.size
  weight : ℝ
  selected : edge∈(stars.trees B).selection.selected
  source_eq : source=(stars.trees B).data.state ((stars.trees B).data.graph.u edge)
  target_eq : target=(stars.trees B).data.state ((stars.trees B).data.graph.v edge)
  sourcePart_eq : sourcePart=parts.components.part source
  targetPart_eq : targetPart=parts.components.part target
  weight_eq : weight=(stars.trees B).data.graph.w edge
  above : grid.cutoff B≤weight

noncomputable def readStoredNumericSignificantEdges (B : Fin stars.blocks.size) :
    (edges : List (Fin (stars.trees B).data.graph.m)) →
    (∀e∈edges,e∈(stars.trees B).selection.selected) →
    Comp (List (StoredNumericSignificantEdge grid parts B))
  | [],_ => Comp.pure []
  | e::rest,selected => by
    let weight := Comp.emit .arrayRead ((stars.trees B).data.graph.w e)
    let cutoff := Comp.emit .arrayRead (grid.cutoff B)
    let test := Comp.realLe cutoff.val weight.val
    let branch := Comp.emit .branch test.val
    let head : Comp (Option (StoredNumericSignificantEdge grid parts B)) :=
      if keep : branch.val=true then by
        let u := Comp.emit .arrayRead ((stars.trees B).data.graph.u e)
        let v := Comp.emit .arrayRead ((stars.trees B).data.graph.v e)
        let su := Comp.emit .arrayRead ((stars.trees B).data.state u.val)
        let sv := Comp.emit .arrayRead ((stars.trees B).data.state v.val)
        let pu := Comp.emit .arrayRead (parts.components.part su.val)
        let pv := Comp.emit .arrayRead (parts.components.part sv.val)
        let stored := Comp.emitN .arrayWrite 6 (e,su.val,sv.val,pu.val,pv.val,weight.val)
        exact {
          val := some {
            edge := stored.val.1
            source := stored.val.2.1
            target := stored.val.2.2.1
            sourcePart := stored.val.2.2.2.1
            targetPart := stored.val.2.2.2.2.1
            weight := stored.val.2.2.2.2.2
            selected := selected e List.mem_cons_self
            source_eq := rfl
            target_eq := rfl
            sourcePart_eq := rfl
            targetPart_eq := rfl
            weight_eq := rfl
            above := of_decide_eq_true keep }
          trace := u.trace++v.trace++su.trace++sv.trace++pu.trace++pv.trace++stored.trace }
      else Comp.pure none
    let tail := readStoredNumericSignificantEdges B rest (fun f hf =>selected f (List.mem_cons_of_mem e hf))
    let output := match head.val with
      | none => Comp.pure tail.val
      | some edge => Comp.emit .arrayWrite (edge::tail.val)
    exact {val := output.val,trace := weight.trace++cutoff.trace++test.trace++branch.trace++head.trace++tail.trace++output.trace}

 theorem readStoredNumericSignificantEdges_ids (B : Fin stars.blocks.size)
    (edges : List (Fin (stars.trees B).data.graph.m))
    (selected : ∀e∈edges,e∈(stars.trees B).selection.selected) :
    (readStoredNumericSignificantEdges grid parts B edges selected).val.map StoredNumericSignificantEdge.edge=
      edges.filter (fun e =>decide (grid.cutoff B≤(stars.trees B).data.graph.w e)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    unfold readStoredNumericSignificantEdges
    simp only [Comp.emit_val,Comp.emitN_val,Comp.realLe]
    by_cases keep : grid.cutoff B≤(stars.trees B).data.graph.w e <;>
      simp only [keep,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,dite_true,dite_false,
        Comp.emit_val,Comp.emitN_val,Comp.pure_val,List.map_cons,ih,List.filter_cons]

 theorem readStoredNumericSignificantEdges_length (B : Fin stars.blocks.size)
    (edges : List (Fin (stars.trees B).data.graph.m))
    (selected : ∀e∈edges,e∈(stars.trees B).selection.selected) :
    (readStoredNumericSignificantEdges grid parts B edges selected).val.length≤edges.length := by
  have h := congrArg List.length (readStoredNumericSignificantEdges_ids grid parts B edges selected)
  rw [List.length_map] at h
  rw [h]
  exact List.length_filter_le _ _

 theorem readStoredNumericSignificantEdges_cost (B : Fin stars.blocks.size)
    (edges : List (Fin (stars.trees B).data.graph.m))
    (selected : ∀e∈edges,e∈(stars.trees B).selection.selected) :
    (readStoredNumericSignificantEdges grid parts B edges selected).cost≤17*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have ht := ih (fun f hf =>selected f (List.mem_cons_of_mem e hf))
    unfold readStoredNumericSignificantEdges
    simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,Comp.realLe,List.length_cons,List.length_nil,List.length_replicate]
    split
    · simp only [List.length_append,Comp.emit,Comp.emitN,List.length_replicate,List.length_cons,List.length_nil]
      change 4+12+(readStoredNumericSignificantEdges grid parts B rest _).cost+1≤_
      omega
    · simp only [Comp.pure,List.length_append,List.length_nil,Nat.add_zero]
      change 4+(readStoredNumericSignificantEdges grid parts B rest _).cost≤_
      omega

end SSSP.Outer
