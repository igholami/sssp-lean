import SSSP.Local.RetainedOwnerReframe
import SSSP.Primitives.RetainedChildReaders
import SSSP.Primitives.RetainedScalarTransport

/-! Actual head/next child columns for the retained MST rooting. The loaded
node-count register controls allocation and traversal; canonical child lists
are never evaluated by this constructor. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

private theorem parentWordBound (input : RetainedMSTSelectionInput G T root capacity live)
    (size : ℕ) (same : size=G.n) :
    ∀i : Fin size,(input.parentCode.castLength same.symm).cells[i.val]'(by
      rw [(input.parentCode.castLength same.symm).size_eq];exact i.isLt)≤size :=by
  subst size
  intro i
  change input.parentCode.cells[i.val]'(by rw [input.parentCode.size_eq];exact i.isLt)≤G.n
  rw [input.parentCode_spec]
  cases parent : (rootedOfTree T root).parent i with
  | none=>simp
  | some p=>simp

structure OwnerChildren (input : RetainedMSTSelectionInput G T root capacity live) where
  nodeWord : ℕ
  nodeWord_eq : nodeWord=G.n
  children : RetainedChildLists (input.parentCode.castLength nodeWord_eq.symm) input.graph.arena live

noncomputable def buildOwnerChildren (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+(input.graph.nWord+1)+3+input.graph.nWord ≤ capacity) :
    Comp (OwnerChildren input) :=
  input.graph.readNodeCount.bindCertified fun size size_eq=>
    have same : size=G.n:=size_eq.trans (ReadonlyGraphInput.readNodeCount_val input.graph)
    have enough : input.graph.arena.cursor+3+(size+1)+3+size≤capacity :=by
      rw [same,←input.graph.nWord_eq];exact space
    Comp.bind (Comp.invoke fun _=>buildRetainedChildLists size (input.parentCode.castLength same.symm)
      input.graph.arena live (RetainedScalarArray.castLength_owned _ _ input.parentCode_owned)
      (parentWordBound input size same) input.graph.bounded input.graph.disjoint enough) fun children=>
        Comp.pure ⟨size,same,children⟩

 theorem buildOwnerChildren_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+(input.graph.nWord+1)+3+input.graph.nWord ≤ capacity) :
    (buildOwnerChildren input space).cost≤37*input.graph.nWord+47 :=by
  unfold buildOwnerChildren
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,Comp.bind_cost',
    Comp.invoke_cost,Comp.pure_cost,Nat.add_zero,ReadonlyGraphInput.readNodeCount_val]
  have cost:=buildRetainedChildLists_cost input.graph.nWord
    (input.parentCode.castLength input.graph.nWord_eq.symm) input.graph.arena live
    (RetainedScalarArray.castLength_owned _ _ input.parentCode_owned)
    (parentWordBound input input.graph.nWord input.graph.nWord_eq) input.graph.bounded input.graph.disjoint space
  change 1+(1+(buildRetainedChildLists input.graph.nWord
    (input.parentCode.castLength input.graph.nWord_eq.symm) input.graph.arena live
    (RetainedScalarArray.castLength_owned _ _ input.parentCode_owned)
    (parentWordBound input input.graph.nWord input.graph.nWord_eq) input.graph.bounded input.graph.disjoint space).cost) ≤ _
  omega

@[inline] def OwnerChildren.frame {input : RetainedMSTSelectionInput G T root capacity live}
    (out : OwnerChildren input) : RetainedMSTSelectionInput G T root capacity
      (out.children.next.span::out.children.heads.span::live) :=
  input.reframe out.children.after out.children.bounded out.children.next_owned.2
    (fun span member=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))

end SSSP.Local.RetainedOwnerResidual
