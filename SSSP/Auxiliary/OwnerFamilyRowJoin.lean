import SSSP.Auxiliary.OwnerFamilyRequests
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))
  {hmst : T.IsMST} (families : OwnerFamilyTopology data hmst)
  (requests : OwnerFamilyRequestTable data families)
  {W : ℕ} (rowPiece : Fin W → Fin (auxGraph D cert).n)
  (rowQ : Fin W → Fin (21*(auxGraph D cert).n+1))

/-- Join family requests to retained width-row pointers. Only keys and pointers
are copied; the shared cell-ID arrays remain in the original row table. -/
noncomputable def joinOwnerFamilyWidthRows
    (complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃row,rowPiece row=piece ∧ (rowQ row).val=q) :=
  WidthRowJoin.build
    (fun f=>(requests.get data families f).piece)
    (fun f=>(requests.get data families f).q) rowPiece rowQ (by
      intro f
      let request:=requests.get data families f
      obtain ⟨row,hpiece,hq⟩:=complete request.piece
        (request.piece_mem data families) request.q.val (request.occupied data families)
      exact ⟨row,hpiece.symm,(Fin.ext hq).symm⟩)

theorem joinOwnerFamilyWidthRows_cost
    (complete : ∀piece∈graphPieceReps D cert,∀q∈occupiedWidths D cert piece,
      ∃row,rowPiece row=piece ∧ (rowQ row).val=q) :
    (joinOwnerFamilyWidthRows data families requests rowPiece rowQ complete).cost≤
      40*(families.groups.size+W)+7*((auxGraph D cert).n+(21*(auxGraph D cert).n+1))+
      8*Nat.clog 2 (21*(auxGraph D cert).n+1)+5 := by
  exact WidthRowJoin.build_cost _ _ _ _ _
end SSSP.Auxiliary
