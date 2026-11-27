import SSSP.Local.RetainedOwnerComponentRun
import SSSP.Local.RetainedOwnerStateExtension
import SSSP.Primitives.RetainedScalarInitialization
import SSSP.Primitives.RetainedScalarTransport

/-! Allocate the component-label column and fill it in retained parent order.
The actual node count and output arena are threaded through both stages. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : Multigraph} {T : SpanningTree G} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

structure ComponentColumn (input : RetainedMSTSelectionInput G T root capacity live) where
  nodeWord : ℕ
  nodeWord_eq : nodeWord=G.n
  allocation : RetainedScalarAllocation (Fin G.n) nodeWord input.graph.arena live

noncomputable def buildComponentColumn (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) : Comp (ComponentColumn input) :=
  input.graph.readNodeCount.bindCertified fun count count_eq=>
  Comp.bind (Comp.emit .wordAdd input.rootWord) fun fallback=>
    have same : count=G.n:=count_eq.trans (ReadonlyGraphInput.readNodeCount_val input.graph)
    have enough : input.graph.arena.cursor+3+count≤capacity :=by rw [same,←input.graph.nWord_eq];exact space
    Comp.bind (Comp.invoke fun _=>initializeRetainedScalarArray (.index G.n) fallback input.graph.arena live
      input.graph.bounded input.graph.disjoint count enough) fun allocation=>
        Comp.pure ⟨count,same,allocation⟩

 theorem buildComponentColumn_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildComponentColumn input space).cost=8*input.graph.nWord+18 :=by
  unfold buildComponentColumn
  simp only [Comp.bindCertified_cost,ReadonlyGraphInput.readNodeCount_cost,Comp.bind_cost',Comp.emit_cost,
    Comp.invoke_cost,initializeRetainedScalarArray_cost,Comp.pure_cost,ReadonlyGraphInput.readNodeCount_val]
  rw [input.graph.nWord_eq]
  omega

structure ComponentOutput (input : RetainedMSTSelectionInput G T root capacity live) (column : ComponentColumn input) where
  frame : RetainedMSTSelectionInput G T root capacity (column.allocation.table.span::live)
  state : ComponentState frame
  frame_eq : frame=input.extend column.allocation

@[inline] def initialComponentState (input : RetainedMSTSelectionInput G T root capacity live)
    (source : State input) (column : ComponentColumn input) : ComponentState (input.extend column.allocation) := {
  source:=source.extend column.allocation
  labels:=column.allocation.table.castLength column.nodeWord_eq
  labels_owned:=RetainedScalarArray.castLength_owned _ _ column.allocation.owned }

noncomputable def buildComponentLabels (input : RetainedMSTSelectionInput G T root capacity live)
    (source : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    Comp (ComponentOutput input (buildComponentColumn input space).val) :=by
  let column:=Comp.invoke fun _=>buildComponentColumn input space
  let frame:=input.extend column.val.allocation
  let initial:=initialComponentState input source column.val
  let zero:=Comp.emit .wordAdd (0+0)
  have progress : zero.val+column.val.nodeWord=frame.graph.nWord :=by
    change 0+column.val.nodeWord=input.graph.nWord
    rw [column.val.nodeWord_eq,input.graph.nWord_eq]
    omega
  let collected:=Comp.invoke fun _=>scanComponents frame column.val.nodeWord zero.val progress initial
  exact {val:=⟨frame,collected.val,rfl⟩,trace:=column.trace++zero.trace++collected.trace}

 theorem buildComponentLabels_cost (input : RetainedMSTSelectionInput G T root capacity live)
    (source : State input) (space : input.graph.arena.cursor+3+input.graph.nWord ≤ capacity) :
    (buildComponentLabels input source space).cost≤44*input.graph.nWord+23 :=by
  let column:=(buildComponentColumn input space).val
  let frame:=input.extend column.allocation
  let initial:=initialComponentState input source column
  have progress : 0+column.nodeWord=frame.graph.nWord :=by
    change 0+column.nodeWord=input.graph.nWord
    rw [column.nodeWord_eq,input.graph.nWord_eq]
    omega
  have collected:=scanComponents_cost frame column.nodeWord 0 progress initial
  conv at collected=>rhs;rw [column.nodeWord_eq,←input.graph.nWord_eq]
  unfold buildComponentLabels
  simp only [Comp.cost,List.length_append]
  change (Comp.invoke fun _=>buildComponentColumn input space).cost+1+
    (Comp.invoke fun _=>scanComponents frame column.nodeWord 0 progress initial).cost≤_
  rw [Comp.invoke_cost,buildComponentColumn_cost,Comp.invoke_cost]
  omega

end SSSP.Local.RetainedOwnerResidual
