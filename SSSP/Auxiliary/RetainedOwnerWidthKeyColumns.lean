import SSSP.Auxiliary.StoredOwnerWidthKeyColumns
import SSSP.Primitives.RetainedScalarProjection

/-! Owned owner-key columns. Actual readers use the allocated spans and retain
their traces. Source-list indexing occurs exclusively in erased certificates. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure RetainedOwnerWidthKeyColumns (capacity : ℕ) (live : List (ScalarSpan capacity))
    (keys : List (OwnerWidthKey (D := D) (cert := cert))) where
  vertices : RetainedScalarArray capacity (Fin (auxGraph D cert).n) keys.length
  pieces : RetainedScalarArray capacity (Fin (auxGraph D cert).n) keys.length
  q : RetainedScalarArray capacity ℕ keys.length
  u : RetainedScalarArray capacity ℕ keys.length
  widths : RetainedScalarArray capacity ℝ keys.length
  ownVertices : ScalarArrayOwnership live vertices
  ownPieces : ScalarArrayOwnership live pieces
  ownQ : ScalarArrayOwnership live q
  ownU : ScalarArrayOwnership live u
  ownWidths : ScalarArrayOwnership live widths
  vertices_eq : vertices.cells.toList=keys.map OwnerWidthKey.vertex
  pieces_eq : pieces.cells.toList=keys.map OwnerWidthKey.piece
  q_eq : q.cells.toList=keys.map OwnerWidthKey.q
  u_eq : u.cells.toList=keys.map OwnerWidthKey.u
  widths_eq : widths.cells.toList=keys.map OwnerWidthKey.width

private theorem readKeyColumn_val {capacity : ℕ} {live : List (ScalarSpan capacity)}
    {α : Type} {keys : List (OwnerWidthKey (D := D) (cert := cert))}
    (field : OwnerWidthKey (D := D) (cert := cert)→α)
    (column : RetainedScalarArray capacity α keys.length) (owned : ScalarArrayOwnership live column)
    (spec : column.cells.toList=keys.map field) (i : Fin keys.length) :
    (readRetainedScalar column owned i).val=field keys[i.val] :=by
  rw [readRetainedScalar_val]
  exact keyScalarAt_eq (⟨column.cells,spec⟩ : KeyScalarColumn keys field) i

variable {capacity : ℕ} {live : List (ScalarSpan capacity)}
  {keys : List (OwnerWidthKey (D := D) (cert := cert))}

@[inline] def readRetainedOwnerPiece (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : Comp (Fin (auxGraph D cert).n) :=
  readRetainedScalar columns.pieces columns.ownPieces i

theorem readRetainedOwnerPiece_val (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : (readRetainedOwnerPiece columns i).val=keys[i.val].piece :=
  readKeyColumn_val OwnerWidthKey.piece columns.pieces columns.ownPieces columns.pieces_eq i

theorem readRetainedOwnerPiece_cost (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : (readRetainedOwnerPiece columns i).cost=4 :=readRetainedScalar_cost columns.pieces columns.ownPieces i

@[inline] def readRetainedOwnerQ (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : Comp (Fin (21*(auxGraph D cert).n+1)) :=by
  let read:=readRetainedScalar columns.q columns.ownQ i
  have hr : read.val=keys[i.val].q :=readKeyColumn_val OwnerWidthKey.q columns.q columns.ownQ columns.q_eq i
  exact {val:=⟨read.val,by rw [hr];exact keys[i.val].q_lt⟩,trace:=read.trace}

theorem readRetainedOwnerQ_val (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : (readRetainedOwnerQ columns i).val.val=keys[i.val].q :=
  readKeyColumn_val OwnerWidthKey.q columns.q columns.ownQ columns.q_eq i

theorem readRetainedOwnerQ_cost (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : (readRetainedOwnerQ columns i).cost=4 :=readRetainedScalar_cost columns.q columns.ownQ i

@[inline] def readRetainedOwnerWidthKey (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : Comp {key : OwnerWidthKey (D := D) (cert := cert) //key=keys[i.val]} :=by
  let vertex:=readRetainedScalar columns.vertices columns.ownVertices i
  let piece:=readRetainedScalar columns.pieces columns.ownPieces i
  let q:=readRetainedScalar columns.q columns.ownQ i
  let u:=readRetainedScalar columns.u columns.ownU i
  let width:=readRetainedScalar columns.widths columns.ownWidths i
  have hv : vertex.val=keys[i.val].vertex :=readKeyColumn_val OwnerWidthKey.vertex columns.vertices columns.ownVertices columns.vertices_eq i
  have hp : piece.val=keys[i.val].piece :=readKeyColumn_val OwnerWidthKey.piece columns.pieces columns.ownPieces columns.pieces_eq i
  have hq : q.val=keys[i.val].q :=readKeyColumn_val OwnerWidthKey.q columns.q columns.ownQ columns.q_eq i
  have hu : u.val=keys[i.val].u :=readKeyColumn_val OwnerWidthKey.u columns.u columns.ownU columns.u_eq i
  have hw : width.val=keys[i.val].width :=readKeyColumn_val OwnerWidthKey.width columns.widths columns.ownWidths columns.widths_eq i
  let key : OwnerWidthKey (D := D) (cert := cert) := {
    vertex:=vertex.val
    nonroot:=by rw [hv];exact keys[i.val].nonroot
    piece:=piece.val
    piece_eq:=by rw [hp,hv];exact keys[i.val].piece_eq
    q:=q.val
    q_eq:=by rw [hq,hv];exact keys[i.val].q_eq
    q_lt:=by rw [hq];exact keys[i.val].q_lt
    u:=u.val
    u_eq:=by rw [hu,hv];exact keys[i.val].u_eq
    u_lt:=by rw [hu];exact keys[i.val].u_lt
    width:=width.val
    width_eq:=by rw [hw,hv];exact keys[i.val].width_eq }
  have he : key=keys[i.val] :=by
    simp only [key,hv,hp,hq,hu,hw]
  exact {val:=⟨key,he⟩,trace:=vertex.trace++piece.trace++q.trace++u.trace++width.trace}

theorem readRetainedOwnerWidthKey_cost (columns : RetainedOwnerWidthKeyColumns capacity live keys)
    (i : Fin keys.length) : (readRetainedOwnerWidthKey columns i).cost=20 :=by
  unfold readRetainedOwnerWidthKey
  simp only [Comp.cost,List.length_append]
  have hv:=readRetainedScalar_cost columns.vertices columns.ownVertices i
  have hp:=readRetainedScalar_cost columns.pieces columns.ownPieces i
  have hq:=readRetainedScalar_cost columns.q columns.ownQ i
  have hu:=readRetainedScalar_cost columns.u columns.ownU i
  have hw:=readRetainedScalar_cost columns.widths columns.ownWidths i
  simp only [Comp.cost] at hv hp hq hu hw
  omega

end SSSP.Auxiliary
