import SSSP.Auxiliary.RetainedJoinRangeCorrectness
import SSSP.Primitives.RetainedGroupRangeSemantics

/-! Pair-key semantics for the actual retained interval join. The partition,
key provenance, and permutation premises describe constructed arrays; they are
erased correctness invariants, not operation-count premises. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Auxiliary.StoredJoinRanges
open SSSP.Model SSSP.Primitives

variable {capacity n requests rows count : ℕ} {live : List (ScalarSpan capacity)}
    {α : Type} (order : RetainedScalarArray capacity (Fin (requests+rows)) n)
    (columns : GroupBoundaryColumns capacity n live)
    (partition : GroupRangePartition columns count) (key : Fin (requests+rows)→α)
    (positionKey : ℕ→α) (key_at : ∀i : Fin n,positionKey i.val=key (handleView order i))
    (boundaries : CompletedGroupKeyBoundaries columns count positionKey)

private def requestHandle (request : Fin requests) : Fin (requests+rows) :=⟨rows+request.val,by omega⟩
private def rowHandle (row : Fin rows) : Fin (requests+rows) :=⟨row.val,by omega⟩

def KeyCompatible (key : Fin (requests+rows)→α) (request : Fin requests) (row : Fin rows) : Prop :=
  key (requestHandle request)=key (rowHandle row)

include partition positionKey key_at boundaries in
theorem retainedKeyRange_compatible (group : Fin n) (used : group.val<count) :
    RangeCompatible (KeyCompatible key) order (columns.lo group) (columns.hi group) :=by
  intro request contains j jl jr row
  obtain ⟨i,il,ir,ihandle⟩:=contains
  have equal:=
    (partition.homogeneous positionKey boundaries group used i.val il ir).trans
      (partition.homogeneous positionKey boundaries group used j.val jl jr).symm
  rw [key_at i,key_at j] at equal
  have hi : handleView order i=requestHandle request :=Fin.ext ihandle
  have hj : handleView order j=rowHandle (requests:=requests) ⟨(handleView order j).val,row⟩ :=Fin.ext rfl
  change key (requestHandle request)=key (rowHandle (requests:=requests) ⟨(handleView order j).val,row⟩)
  rw [hi,hj] at equal
  exact equal

/-- All scalar handle IDs are still present after the two stable sorts. -/
theorem retainedHandle_position (permutation : order.cells.toList.Perm (List.finRange (requests+rows)))
    (handle : Fin (requests+rows)) : ∃i : Fin n,handleView order i=handle :=by
  have member : handle∈order.cells.toList :=permutation.mem_iff.mpr (List.mem_finRange handle)
  obtain ⟨index,inside,equal⟩:=List.mem_iff_getElem.mp member
  have bound : index<n :=by simpa only [Array.length_toList,order.size_eq] using inside
  refine ⟨⟨index,bound⟩,?_⟩
  simpa only [handleView,Array.getElem_toList] using equal

include partition positionKey key_at boundaries in
theorem retainedKeyRange_coverage
    (between_equal : ∀a b c,a≤b → b≤c → c<n → positionKey a=positionKey c → positionKey a=positionKey b)
    (permutation : order.cells.toList.Perm (List.finRange (requests+rows)))
    (presence : ∀request : Fin requests,∃row : Fin rows,KeyCompatible key request row)
    (group : Fin n) (used : group.val<count) :
    RangeRowCoverage order (columns.lo group) (columns.hi group) :=by
  intro request contains
  obtain ⟨i,il,ir,ihandle⟩:=contains
  obtain ⟨row,compatible⟩:=presence request
  obtain ⟨j,jhandle⟩:=retainedHandle_position order permutation (rowHandle (requests:=requests) row)
  have in_range : j.val<n :=j.isLt
  obtain ⟨other,otherUsed,jl,jr⟩:=partition.covers j.val in_range
  have hi : handleView order i=requestHandle request :=Fin.ext ihandle
  have equal : positionKey i.val=positionKey j.val :=by
    rw [key_at i,key_at j,hi,jhandle]
    exact compatible
  have same : group=other :=by
    by_cases ordered : i.val≤j.val
    · exact partition.same_group_of_equal positionKey boundaries between_equal
        i.val j.val ordered j.isLt equal group other used otherUsed il ir jl jr
    · exact (partition.same_group_of_equal positionKey boundaries between_equal
        j.val i.val (by omega) i.isLt equal.symm other group otherUsed used jl jr il ir).symm
  subst other
  refine ⟨j,jl,jr,?_⟩
  rw [jhandle]
  exact row.isLt

end SSSP.Auxiliary.StoredJoinRanges
