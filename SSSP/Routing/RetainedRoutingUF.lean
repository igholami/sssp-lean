import SSSP.Routing.BandQuotients
import SSSP.Primitives.RetainedScalarGeneration

/-! Concrete routing-only smaller-to-larger state. The `SmallLargeUF` index is
erased semantic evidence, never a stored members function or a runtime lookup.
Each executable operation below accesses its actual scalar column. This
backend's O(r log r) scope is the compressed routing instance, not a full-graph
replacement for the paper's MST implementation. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

/-- Erased next-pointer semantics: the tail points to itself; cached size terminates traversal. -/
def RoutingUFLinks {capacity r : ℕ} (next : RetainedScalarArray capacity (Fin r) r) : List (Fin r)→Prop
  | []=>True
  | [v]=>next.cells[v.val]'(by rw [next.size_eq];exact v.isLt)=v
  | v::w::rest=>next.cells[v.val]'(by rw [next.size_eq];exact v.isLt)=w ∧RoutingUFLinks next (w::rest)

structure RetainedRoutingUF {capacity : ℕ} (r : ℕ) (reference : SmallLargeUF r)
    (live : List (ScalarSpan capacity)) where
  comp : RetainedScalarArray capacity (Fin r) r
  next : RetainedScalarArray capacity (Fin r) r
  sizes : RetainedScalarArray capacity ℕ r
  heads : RetainedScalarArray capacity (Fin r) r
  tails : RetainedScalarArray capacity (Fin r) r
  compOwned : ScalarArrayOwnership live comp
  nextOwned : ScalarArrayOwnership live next
  sizesOwned : ScalarArrayOwnership live sizes
  headsOwned : ScalarArrayOwnership live heads
  tailsOwned : ScalarArrayOwnership live tails
  separate : [tails.span,heads.span,sizes.span,next.span,comp.span].Pairwise ScalarSpan.Disjoint
  numComps : ℕ
  numComps_eq : numComps=reference.numComps
  comp_eq : ∀i : Fin r,comp.cells[i.val]'(by rw [comp.size_eq];exact i.isLt)=reference.comp i
  size_eq : ∀i : Fin r,sizes.cells[i.val]'(by rw [sizes.size_eq];exact i.isLt)=(reference.members i).length
  head_eq : ∀i : Fin r,(reference.members i).head?=
    if (reference.members i).length=0 then none else some (heads.cells[i.val]'(by rw [heads.size_eq];exact i.isLt))
  tail_eq : ∀i : Fin r,(reference.members i).getLast?=
    if (reference.members i).length=0 then none else some (tails.cells[i.val]'(by rw [tails.size_eq];exact i.isLt))
  links : ∀i : Fin r,RoutingUFLinks next (reference.members i)

namespace RetainedRoutingUF
variable {capacity r : ℕ} {reference : SmallLargeUF r} {live : List (ScalarSpan capacity)}

@[inline] def find (state : RetainedRoutingUF r reference live) (v : Fin r) : Comp (Fin r) :=
  readRetainedScalar state.comp state.compOwned v
@[inline] def readSize (state : RetainedRoutingUF r reference live) (c : Fin r) : Comp ℕ :=
  readRetainedScalar state.sizes state.sizesOwned c
@[inline] def readHead (state : RetainedRoutingUF r reference live) (c : Fin r) : Comp (Fin r) :=
  readRetainedScalar state.heads state.headsOwned c
@[inline] def readTail (state : RetainedRoutingUF r reference live) (c : Fin r) : Comp (Fin r) :=
  readRetainedScalar state.tails state.tailsOwned c
@[inline] def readNext (state : RetainedRoutingUF r reference live) (v : Fin r) : Comp (Fin r) :=
  readRetainedScalar state.next state.nextOwned v

@[simp] theorem find_val (state : RetainedRoutingUF r reference live) (v : Fin r) :
    (state.find v).val=reference.comp v :=(readRetainedScalar_val _ _ _).trans (state.comp_eq v)
@[simp] theorem find_cost (state : RetainedRoutingUF r reference live) (v : Fin r) : (state.find v).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readSize_val (state : RetainedRoutingUF r reference live) (v : Fin r) :
    (state.readSize v).val=(reference.members v).length :=(readRetainedScalar_val _ _ _).trans (state.size_eq v)
@[simp] theorem readSize_cost (state : RetainedRoutingUF r reference live) (v : Fin r) : (state.readSize v).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readHead_cost (state : RetainedRoutingUF r reference live) (v : Fin r) : (state.readHead v).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readTail_cost (state : RetainedRoutingUF r reference live) (v : Fin r) : (state.readTail v).cost=4 :=readRetainedScalar_cost _ _ _
@[simp] theorem readNext_cost (state : RetainedRoutingUF r reference live) (v : Fin r) : (state.readNext v).cost=4 :=readRetainedScalar_cost _ _ _

end RetainedRoutingUF
end SSSP.Routing
