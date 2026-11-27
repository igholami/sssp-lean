import SSSP.Local.RetainedOwnerCorridorColumns
import SSSP.Local.RetainedOwnerCorridorRowStep

/-! Consume each actual fixed-register corridor immediately into scalar
columns, alongside the persistent cut-bit updates. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n}
  {capacity reserved : ℕ} {live : List (ScalarSpan capacity)}

structure BufferedOwnerCutState (input : RetainedMSTSelectionInput G T root capacity live) (reserved : ℕ) where
  cuts : OwnerCutState input
  columns : CorridorColumns G capacity live reserved

@[inline] noncomputable def emitOwnerCorridorRow (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BufferedOwnerCutState input reserved) (row : Fin G.n)
    (room : state.columns.source.written+2≤reserved) : Comp (BufferedOwnerCutState input reserved) :=
  (Comp.invoke fun _=>ownerCorridorRowStep input state.cuts row).bindCertified fun computed computed_eq=>
  (appendOptionalCorridor state.columns computed.component (by omega)).bindCertified fun first first_eq=>
    have room2 : first.source.written<reserved :=by
      rw [first_eq]
      have bound:=appendOptionalCorridor_written_le state.columns computed.component (by omega)
      omega
    Comp.bind (appendOptionalCorridor first computed.adjacent room2) fun second=>
      Comp.pure ⟨computed.state,second⟩

 theorem emitOwnerCorridorRow_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BufferedOwnerCutState input reserved) (row : Fin G.n)
    (room : state.columns.source.written+2≤reserved) :
    (emitOwnerCorridorRow input state row room).cost≤180+44*componentCorridorEdges input
      state.cuts.boundaries state.cuts.boundaryBounds state.cuts.boundaryPairs row :=by
  have step:=ownerCorridorRowStep_cost input state.cuts row
  let computed:=(ownerCorridorRowStep input state.cuts row).val
  have first:=appendOptionalCorridor_cost state.columns computed.component (by omega)
  let firstOut:=(appendOptionalCorridor state.columns computed.component (by omega)).val
  have bound:=appendOptionalCorridor_written_le state.columns computed.component (by omega)
  have room2 : firstOut.source.written<reserved:=by dsimp only [firstOut];omega
  have second:=appendOptionalCorridor_cost firstOut computed.adjacent room2
  unfold emitOwnerCorridorRow
  simp only [Comp.bindCertified_cost,Comp.bind_cost',Comp.invoke_cost,Comp.invoke_val,Comp.pure_cost]
  dsimp only [firstOut,computed] at first second
  omega

 theorem emitOwnerCorridorRow_written (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BufferedOwnerCutState input reserved) (row : Fin G.n)
    (room : state.columns.source.written+2≤reserved) :
    (emitOwnerCorridorRow input state row room).val.columns.source.written≤state.columns.source.written+2 :=by
  let computed:=(ownerCorridorRowStep input state.cuts row).val
  let first:=(appendOptionalCorridor state.columns computed.component (by omega)).val
  have firstBound:=appendOptionalCorridor_written_le state.columns computed.component (by omega)
  have room2 : first.source.written<reserved:=by dsimp only [first];omega
  have secondBound:=appendOptionalCorridor_written_le first computed.adjacent room2
  change (appendOptionalCorridor first computed.adjacent room2).val.source.written≤_
  dsimp only [first] at secondBound ⊢
  omega

 theorem emitOwnerCorridorRow_boundaries (input : RetainedMSTSelectionInput G T root capacity live)
    (state : BufferedOwnerCutState input reserved) (row : Fin G.n)
    (room : state.columns.source.written+2≤reserved) :
    (emitOwnerCorridorRow input state row room).val.cuts.boundaries=state.cuts.boundaries :=rfl

end SSSP.Local.RetainedOwnerResidual
