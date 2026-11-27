import SSSP.Local.RetainedOwnerComponentCorridor
import SSSP.Primitives.RetainedScalarPrefix

/-! Persistent corridor records use four disjoint scalar columns. The row
bundle is unpacked immediately; no compound row is treated as one RAM cell. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {capacity reserved : ℕ} {live : List (ScalarSpan capacity)}

structure CorridorColumns (G : Multigraph) (capacity : ℕ) (live : List (ScalarSpan capacity)) (reserved : ℕ) where
  source : RetainedScalarPrefix capacity (Fin G.n) reserved
  target : RetainedScalarPrefix capacity (Fin G.n) reserved
  length : RetainedScalarPrefix capacity ℝ reserved
  cutChild : RetainedScalarPrefix capacity (Fin G.n) reserved
  source_owned : ScalarPrefixOwnership live source
  target_owned : ScalarPrefixOwnership live target
  length_owned : ScalarPrefixOwnership live length
  cutChild_owned : ScalarPrefixOwnership live cutChild
  target_written : target.written=source.written
  length_written : length.written=source.written
  cutChild_written : cutChild.written=source.written
  distinct : [source.span,target.span,length.span,cutChild.span].Pairwise ScalarSpan.Disjoint

@[inline] def appendCorridorColumns (columns : CorridorColumns G capacity live reserved)
    (row : ComponentCorridor G) (room : columns.source.written<reserved) :
    Comp (CorridorColumns G capacity live reserved) :=
  (Comp.invoke fun _=>appendRetainedScalarPrefix columns.source columns.source_owned row.source room).bindCertified fun source source_eq=>
  (Comp.invoke fun _=>appendRetainedScalarPrefix columns.target columns.target_owned row.target
    (by rw [columns.target_written];exact room)).bindCertified fun target target_eq=>
  (Comp.invoke fun _=>appendRetainedScalarPrefix columns.length columns.length_owned row.length
    (by rw [columns.length_written];exact room)).bindCertified fun length length_eq=>
  (Comp.invoke fun _=>appendRetainedScalarPrefix columns.cutChild columns.cutChild_owned row.maximum.child
    (by rw [columns.cutChild_written];exact room)).bindCertified fun child child_eq=>
    have source_span : source.span=columns.source.span:=by rw [source_eq,Comp.invoke_val];rfl
    have target_span : target.span=columns.target.span:=by rw [target_eq,Comp.invoke_val];rfl
    have length_span : length.span=columns.length.span:=by rw [length_eq,Comp.invoke_val];rfl
    have child_span : child.span=columns.cutChild.span:=by rw [child_eq,Comp.invoke_val];rfl
    Comp.pure {
      source:=source
      target:=target
      length:=length
      cutChild:=child
      source_owned:=by change source.span∈live ∧live.Pairwise ScalarSpan.Disjoint;rw [source_span];exact columns.source_owned
      target_owned:=by change target.span∈live ∧live.Pairwise ScalarSpan.Disjoint;rw [target_span];exact columns.target_owned
      length_owned:=by change length.span∈live ∧live.Pairwise ScalarSpan.Disjoint;rw [length_span];exact columns.length_owned
      cutChild_owned:=by change child.span∈live ∧live.Pairwise ScalarSpan.Disjoint;rw [child_span];exact columns.cutChild_owned
      target_written:=by rw [source_eq,target_eq,Comp.invoke_val,Comp.invoke_val,appendRetainedScalarPrefix_written,
        appendRetainedScalarPrefix_written,columns.target_written]
      length_written:=by rw [source_eq,length_eq,Comp.invoke_val,Comp.invoke_val,appendRetainedScalarPrefix_written,
        appendRetainedScalarPrefix_written,columns.length_written]
      cutChild_written:=by rw [source_eq,child_eq,Comp.invoke_val,Comp.invoke_val,appendRetainedScalarPrefix_written,
        appendRetainedScalarPrefix_written,columns.cutChild_written]
      distinct:=by rw [source_span,target_span,length_span,child_span];exact columns.distinct }

 theorem appendCorridorColumns_cost (columns : CorridorColumns G capacity live reserved)
    (row : ComponentCorridor G) (room : columns.source.written<reserved) :
    (appendCorridorColumns columns row room).cost=24 :=by
  simp only [appendCorridorColumns,Comp.bindCertified_cost,Comp.invoke_cost,
    appendRetainedScalarPrefix_cost,Comp.pure_cost]

 theorem appendCorridorColumns_written (columns : CorridorColumns G capacity live reserved)
    (row : ComponentCorridor G) (room : columns.source.written<reserved) :
    (appendCorridorColumns columns row room).val.source.written=columns.source.written+1 :=rfl

@[inline] def appendOptionalCorridor (columns : CorridorColumns G capacity live reserved)
    (row : Option (ComponentCorridor G)) (room : columns.source.written<reserved) :
    Comp (CorridorColumns G capacity live reserved) :=
  Comp.bind (Comp.branchValue row) fun present=>
    match present with
    | none=>Comp.pure columns
    | some value=>appendCorridorColumns columns value room

 theorem appendOptionalCorridor_cost (columns : CorridorColumns G capacity live reserved)
    (row : Option (ComponentCorridor G)) (room : columns.source.written<reserved) :
    (appendOptionalCorridor columns row room).cost≤25 :=by
  unfold appendOptionalCorridor
  simp only [Comp.bind_cost',Comp.branchValue_cost,Comp.branchValue_val]
  cases row
  · simp only [Comp.pure_cost];omega
  · rw [appendCorridorColumns_cost]

 theorem appendOptionalCorridor_written_le (columns : CorridorColumns G capacity live reserved)
    (row : Option (ComponentCorridor G)) (room : columns.source.written<reserved) :
    (appendOptionalCorridor columns row room).val.source.written≤columns.source.written+1 :=by
  cases row with
  | none=>change columns.source.written≤columns.source.written+1;omega
  | some value=>exact le_of_eq (appendCorridorColumns_written columns value room)

end SSSP.Local.RetainedOwnerResidual
