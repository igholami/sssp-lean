import SSSP.Local.RetainedCorridorAdvanceData
import SSSP.Local.OwnerCorridorConstruction

/-! Cached parent-edge candidates give the actual first edge of the
mathematical path to a common ancestor. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ}
  {live : List (ScalarSpan capacity)}

 theorem corridorCandidate_parent_step (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (edge : CorridorCandidate G.toMultigraph) (valid : edge.ParentWitness input) (x p : Fin G.n)
    (child : edge.child=x) (parent : (rootedOfTree T root).parent x=some p) :
    edge.id∈T.edges ∧G.toMultigraph.EdgeStep x p edge.id :=by
  let code (v : Fin G.n):=input.parentEdge.cells[v.val]'(by rw [input.parentEdge.size_eq];exact v.isLt)
  have original : code edge.child=edge.id.val+1:=valid.2
  have agree:=congrArg code child
  have actual : code x=edge.id.val+1:=agree.symm.trans original
  obtain ⟨member,q,ancestor,step⟩:=input.parentEdge_spec x edge.id actual
  have same : q=p:=Option.some.inj (ancestor.symm.trans parent)
  subst q
  exact ⟨member,step⟩

 theorem corridorCandidate_parent_path (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (edge : CorridorCandidate G.toMultigraph) (valid : edge.ParentWitness input) (x p a : Fin G.n)
    (child : edge.child=x) (parent : (rootedOfTree T root).parent x=some p)
    (ancestor : (rootedOfTree T root).IsAncestor a p) :
    ∃step : G.toMultigraph.EdgeStep x p edge.id,
      treePath T x a=.cons edge.id step (treePath T p a) :=by
  obtain ⟨member,step⟩:=corridorCandidate_parent_step input edge valid x p child parent
  obtain ⟨f,hf,hs,edgeRef,path⟩:=treePath_parent_ancestor_cons G T root x p a parent ancestor
  have edgeEq : edge.id=f :=by
    have walks:=(treePath_of_edge T member step).symm.trans (treePath_of_edge T hf hs)
    have lists:=congrArg (fun walk : G.toMultigraph.Walk x p=>walk.edgeList) walks
    simpa only [Multigraph.Walk.edgeList,List.cons.injEq,and_true] using lists
  subst f
  exact ⟨hs,path⟩

 theorem corridorCandidate_parent_length (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (edge : CorridorCandidate G.toMultigraph) (valid : edge.ParentWitness input) (x p a : Fin G.n)
    (child : edge.child=x) (parent : (rootedOfTree T root).parent x=some p)
    (ancestor : (rootedOfTree T root).IsAncestor a p) :
    D_T T x a=edge.weight+D_T T p a :=by
  obtain ⟨step,path⟩:=corridorCandidate_parent_path input edge valid x p a child parent ancestor
  change (treePath T x a).len=edge.weight+(treePath T p a).len
  rw [path]
  change G.toMultigraph.w edge.id+(treePath T p a).len=edge.weight+(treePath T p a).len
  rw [edge.weight_eq]

end SSSP.Local
