import SSSP.Routing.RetainedRoutingUFUnion

/-! Erased chain invariants for the actual single-pointer splice. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingUFLinks_congr {capacity r : ℕ}
    (a b : RetainedScalarArray capacity (Fin r) r) (nodes : List (Fin r))
    (same : ∀v∈nodes,b.cells[v.val]'(by rw [b.size_eq];exact v.isLt)=
      a.cells[v.val]'(by rw [a.size_eq];exact v.isLt))
    (links : RoutingUFLinks a nodes) : RoutingUFLinks b nodes :=by
  induction nodes with
  | nil=>trivial
  | cons v rest ih=>
    cases rest with
    | nil=>
      change b.cells[v.val]'_=v
      rw [same v (by simp)]
      exact links
    | cons w tail=>
      change b.cells[v.val]'_=w ∧RoutingUFLinks b (w::tail)
      refine ⟨?_,ih (fun x hx=>same x (List.mem_cons_of_mem v hx)) links.2⟩
      rw [same v (by simp)]
      exact links.1

 theorem routingUFLinks_write_frame {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (next : RetainedScalarArray capacity (Fin r) r) (owned : ScalarArrayOwnership live next)
    (index value : Fin r) (nodes : List (Fin r)) (outside : index∉nodes)
    (links : RoutingUFLinks next nodes) :
    RoutingUFLinks (writeRetainedScalar next owned index value).val nodes :=by
  apply routingUFLinks_congr next _ nodes _ links
  intro v member
  apply writeRetainedScalar_other
  intro equal
  exact outside (equal.symm ▸ member)

 theorem routingUFLinks_splice {capacity r : ℕ} {live : List (ScalarSpan capacity)}
    (next : RetainedScalarArray capacity (Fin r) r) (owned : ScalarArrayOwnership live next)
    (small big : List (Fin r)) (tail head : Fin r)
    (small_nodup : small.Nodup) (last : small.getLast?=some tail) (first : big.head?=some head)
    (outside : tail∉big) (small_links : RoutingUFLinks next small) (big_links : RoutingUFLinks next big) :
    RoutingUFLinks (writeRetainedScalar next owned tail head).val (small++big) :=by
  induction small with
  | nil=>simp at last
  | cons v rest ih=>
    cases rest with
    | nil=>
      have vt : v=tail :=by simpa using last
      subst tail
      cases big with
      | nil=>simp at first
      | cons w ws=>
        have wh : w=head :=by simpa using first
        subst head
        change (writeRetainedScalar next owned v w).val.cells[v.val]'_=w ∧
          RoutingUFLinks (writeRetainedScalar next owned v w).val (w::ws)
        exact ⟨writeRetainedScalar_at _ _ _ _ _ |>.trans (by simp),
          routingUFLinks_write_frame next owned v w (w::ws) outside big_links⟩
    | cons w ws=>
      have tailLast : (w::ws).getLast?=some tail :=by simpa using last
      have tailMem : tail∈w::ws :=List.mem_of_mem_getLast? (by rw [tailLast];simp)
      have ne : v≠tail :=by
        intro equal
        exact (List.nodup_cons.mp small_nodup).1 (equal ▸ tailMem)
      change (writeRetainedScalar next owned tail head).val.cells[v.val]'_=w ∧
        RoutingUFLinks (writeRetainedScalar next owned tail head).val ((w::ws)++big)
      refine ⟨?_,ih (List.nodup_cons.mp small_nodup).2 tailLast small_links.2⟩
      rw [writeRetainedScalar_other _ _ _ _ _ (Ne.symm ne)]
      exact small_links.1

end SSSP.Routing
