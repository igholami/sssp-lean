import SSSP.Primitives.RetainedScalarStack
import SSSP.Primitives.RetainedPrefixMutation

/-! Explicit two-word traversal frames: vertex ID and next-child pointer.
Every push/pop touches actual scalar columns in the caller's live inventory. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

structure RetainedTraversalStack (capacity n : ℕ) (live : List (ScalarSpan capacity)) where
  nodes : RetainedScalarPrefix capacity ℕ n
  links : RetainedScalarPrefix capacity ℕ n
  nodes_owned : ScalarPrefixOwnership live nodes
  links_owned : ScalarPrefixOwnership live links
  separate : nodes.span.Disjoint links.span
  same_height : links.written=nodes.written
  nodes_valid : ∀i : Fin n,i.val<nodes.written→nodes.cells[i.val]'(by rw [nodes.size_eq];exact i.isLt)<n
  links_valid : ∀i : Fin n,i.val<links.written→links.cells[i.val]'(by rw [links.size_eq];exact i.isLt)≤n

namespace RetainedTraversalStack
variable {capacity n : ℕ} {live : List (ScalarSpan capacity)}
abbrev height (stack : RetainedTraversalStack capacity n live) : ℕ:=stack.nodes.written

@[inline] def push (stack : RetainedTraversalStack capacity n live) (node : Fin n) (link : ℕ)
    (link_bound : link≤n) (room : stack.height<n) : Comp (RetainedTraversalStack capacity n live) :=by
  let nodes:=appendRetainedScalarPrefix stack.nodes stack.nodes_owned node.val room
  let links:=appendRetainedScalarPrefix stack.links stack.links_owned link (by rw [stack.same_height];exact room)
  let result : RetainedTraversalStack capacity n live := {
    nodes:=nodes.val
    links:=links.val
    nodes_owned:=appendRetainedScalarPrefix_owned _ _ _ _
    links_owned:=appendRetainedScalarPrefix_owned _ _ _ _
    separate:=by rw [appendRetainedScalarPrefix_span,appendRetainedScalarPrefix_span];exact stack.separate
    same_height:=by simp only [nodes,links,appendRetainedScalarPrefix_written,stack.same_height]
    nodes_valid:=by
      intro i written
      simp only [nodes,appendRetainedScalarPrefix_written] at written
      simp only [nodes,appendRetainedScalarPrefix_cells,Array.getElem_set]
      split_ifs with atEnd
      · exact node.isLt
      · exact stack.nodes_valid i (by change i.val<stack.nodes.written;omega)
    links_valid:=by
      intro i written
      simp only [links,appendRetainedScalarPrefix_written] at written
      simp only [links,appendRetainedScalarPrefix_cells,Array.getElem_set]
      split_ifs with atEnd
      · exact link_bound
      · exact stack.links_valid i (by omega) }
  exact ⟨result,nodes.trace++links.trace⟩

@[simp] theorem push_cost (stack : RetainedTraversalStack capacity n live) (node : Fin n) (link : ℕ)
    (link_bound : link≤n) (room : stack.height<n) : (stack.push node link link_bound room).cost=10 :=by
  unfold push
  simp only [Comp.cost,List.length_append]
  change (appendRetainedScalarPrefix stack.nodes stack.nodes_owned node.val room).cost+
    (appendRetainedScalarPrefix stack.links stack.links_owned link _).cost=10
  rw [appendRetainedScalarPrefix_cost,appendRetainedScalarPrefix_cost]

@[simp] theorem push_height (stack : RetainedTraversalStack capacity n live) (node : Fin n) (link : ℕ)
    (link_bound : link≤n) (room : stack.height<n) : (stack.push node link link_bound room).val.height=stack.height+1 :=by
  unfold push height
  exact appendRetainedScalarPrefix_written stack.nodes stack.nodes_owned node.val room

@[inline] def pop (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    Comp (RetainedTraversalStack capacity n live) :=by
  let nodes:=popRetainedScalarPrefix stack.nodes stack.nodes_owned positive
  let links:=popRetainedScalarPrefix stack.links stack.links_owned (by rw [stack.same_height];exact positive)
  let result : RetainedTraversalStack capacity n live := {
    nodes:=nodes.val.after
    links:=links.val.after
    nodes_owned:=by exact stack.nodes_owned
    links_owned:=by exact stack.links_owned
    separate:=by rw [nodes.val.span_eq,links.val.span_eq];exact stack.separate
    same_height:=by have a:=nodes.val.written_eq;have b:=links.val.written_eq;have h:=stack.same_height;omega
    nodes_valid:=by
      intro i written
      have h:=nodes.val.written_eq
      exact stack.nodes_valid i (by omega)
    links_valid:=by
      intro i written
      have h:=links.val.written_eq
      exact stack.links_valid i (by omega) }
  exact ⟨result,nodes.trace++links.trace⟩

@[simp] theorem pop_cost (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.pop positive).cost=10 :=by
  unfold pop
  simp only [Comp.cost,List.length_append]
  change (popRetainedScalarPrefix stack.nodes stack.nodes_owned positive).cost+
    (popRetainedScalarPrefix stack.links stack.links_owned _).cost=10
  rw [popRetainedScalarPrefix_cost,popRetainedScalarPrefix_cost]

@[simp] theorem pop_height (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.pop positive).val.height+1=stack.height :=by
  unfold pop height
  exact (popRetainedScalarPrefix stack.nodes stack.nodes_owned positive).val.written_eq

@[inline] def topNode (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) : Comp (Fin n) :=
  Comp.bindProduced (Comp.wordSub stack.nodes.written 1) fun position same=>
    have inside : position<n :=by rw [←same,Comp.wordSub_val];have hp : 0<stack.nodes.written :=positive;have:=stack.nodes.written_le;omega
    have readable : position<stack.nodes.written :=by rw [←same,Comp.wordSub_val];change stack.nodes.written-1<stack.nodes.written;have hp : 0<stack.nodes.written :=positive;omega
    Comp.bindProduced (readRetainedScalarPrefix stack.nodes stack.nodes_owned ⟨position,inside⟩ readable) fun node sameNode=>
      Comp.pure ⟨node,by rw [←sameNode,readRetainedScalarPrefix_val];exact stack.nodes_valid _ readable⟩

@[simp] theorem topNode_cost (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.topNode positive).cost=5 :=by
  simp only [topNode,Comp.bindProduced_cost,Comp.wordSub_cost,readRetainedScalarPrefix_cost,Comp.pure_cost]

@[inline] def topLink (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) : Comp ℕ :=
  Comp.bindProduced (Comp.wordSub stack.links.written 1) fun position same=>
    have inside : position<n :=by rw [←same,Comp.wordSub_val];have:=stack.links.written_le;have h:=stack.same_height;have hp : 0<stack.nodes.written :=positive;omega
    have readable : position<stack.links.written :=by rw [←same,Comp.wordSub_val];have h:=stack.same_height;change stack.links.written-1<stack.links.written;have hp : 0<stack.nodes.written :=positive;omega
    readRetainedScalarPrefix stack.links stack.links_owned ⟨position,inside⟩ readable

@[simp] theorem topLink_cost (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height) :
    (stack.topLink positive).cost=5 :=by
  simp only [topLink,Comp.bindProduced_cost,Comp.wordSub_cost,readRetainedScalarPrefix_cost]

@[inline] def setTopLink (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height)
    (value : ℕ) (value_bound : value≤n) : Comp (RetainedTraversalStack capacity n live) :=by
  let position:=Comp.wordSub stack.links.written 1
  have inside : position.val<n :=by change stack.links.written-1<n;have:=stack.links.written_le;have h:=stack.same_height;have hp : 0<stack.nodes.written :=positive;omega
  have readable : position.val<stack.links.written :=by change stack.links.written-1<stack.links.written;have h:=stack.same_height;have hp : 0<stack.nodes.written :=positive;omega
  let links:=writeRetainedScalarPrefix stack.links stack.links_owned ⟨position.val,inside⟩ readable value
  let result : RetainedTraversalStack capacity n live := {
    nodes:=stack.nodes
    links:=links.val
    nodes_owned:=stack.nodes_owned
    links_owned:=writeRetainedScalarPrefix_owned _ _ _ _ _
    separate:=by rw [writeRetainedScalarPrefix_span];exact stack.separate
    same_height:=by rw [writeRetainedScalarPrefix_written];exact stack.same_height
    nodes_valid:=stack.nodes_valid
    links_valid:=by
      intro i written
      simp only [links,writeRetainedScalarPrefix_written] at written
      simp only [links,writeRetainedScalarPrefix_cells,Array.getElem_set]
      split_ifs
      · exact value_bound
      · exact stack.links_valid i written }
  exact ⟨result,position.trace++links.trace⟩

@[simp] theorem setTopLink_cost (stack : RetainedTraversalStack capacity n live) (positive : 0<stack.height)
    (value : ℕ) (value_bound : value≤n) : (stack.setTopLink positive value value_bound).cost=5 :=by
  unfold setTopLink
  simp only [Comp.cost,List.length_append]
  change (Comp.wordSub stack.links.written 1).cost+
    (writeRetainedScalarPrefix stack.links stack.links_owned _ _ value).cost=5
  rw [Comp.wordSub_cost,writeRetainedScalarPrefix_cost]
end RetainedTraversalStack
end SSSP.Primitives
