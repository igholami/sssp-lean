import SSSP.Outer.StoredAugmentedOrdinaryReads
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

structure StoredAugmentedArc where
  source : Fin data.size
  target : Fin data.size
  kind : AugArcKind (outerPrunedGraph D cert hmst).m
  length : ℝ
  valid : AugHasArc D cert hmst (data.index.symm source) (data.index.symm target) kind
  length_eq : length=augArcLen D cert hmst kind

noncomputable def StoredAugmentedStatePacking.readOrdinary (v : Fin G.n) (kind : CopyKind)
    (hv : (outerRadialParams D cert hmst).isValidCopy v kind=true) :
    Comp {i : Fin data.size //i=data.index (.ord ⟨(v,kind),hv⟩)} := by
  let run:=readStoredOuterOrdinaryCopy ordinary v kind hv
  let i : Fin data.size:=Fin.castAdd (data.special.inverse.size+data.special.inverse.size) run.val.val
  have hi : i=data.index (.ord ⟨(v,kind),hv⟩) := by
    rw [data.index_eq]
    change Fin.castAdd _ run.val.val=Fin.castAdd _ (ordinary.index ⟨(v,kind),hv⟩)
    exact congrArg (Fin.castAdd _) run.val.property
  exact {val:=⟨i,hi⟩,trace:=run.trace}

@[simp] theorem StoredAugmentedStatePacking.readOrdinary_cost (v : Fin G.n) (kind : CopyKind)
    (hv : (outerRadialParams D cert hmst).isValidCopy v kind=true) : (data.readOrdinary v kind hv).cost=5 :=
  readStoredOuterOrdinaryCopy_cost ordinary v kind hv

/-- Read both actual endpoint IDs of an exit arc and copy its zero length/tag. -/
noncomputable def readStoredAugmentedExitArc (v : {v : Fin G.n //v∉D.A}) : Comp (StoredAugmentedArc data) := by
  let source:=data.readTreeOut v
  let target:=data.readOrdinary v.val .outNative rfl
  let zero:=Comp.emit .realZero (0:ℝ)
  let arc : StoredAugmentedArc data:={
    source:=source.val.val
    target:=target.val.val
    kind:=.exitTreeOut
    length:=zero.val
    valid:=by
      rw [source.val.property,target.val.property,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact ⟨v,rfl,rfl⟩
    length_eq:=rfl }
  let out:=Comp.emitN .arrayWrite 4 arc
  exact {val:=out.val,trace:=source.trace++target.trace++zero.trace++out.trace}

@[simp] theorem readStoredAugmentedExitArc_source (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedExitArc data v).val.source=data.index (.treeOut v):=
  (data.readTreeOut v).val.property

@[simp] theorem readStoredAugmentedExitArc_target (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedExitArc data v).val.target=data.index (.ord ((outerRadialParams D cert hmst).outNativeState v.val)):=
  (data.readOrdinary v.val .outNative rfl).val.property

@[simp] theorem readStoredAugmentedExitArc_kind (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedExitArc data v).val.kind=.exitTreeOut:=rfl

@[simp] theorem readStoredAugmentedExitArc_cost (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedExitArc data v).cost=15 := by
  simp only [readStoredAugmentedExitArc,Comp.cost,List.length_append]
  change (data.readTreeOut v).cost+(data.readOrdinary v.val .outNative rfl).cost+1+4=15
  erw [StoredAugmentedStatePacking.readTreeOut_cost]

noncomputable def readStoredAugmentedExitArcs :
    List {v : Fin G.n //v∉D.A}→Comp (List (StoredAugmentedArc data))
  | []=>Comp.pure []
  | v::rest=>Comp.bind (Comp.emit .arrayRead v) fun v=>
      Comp.bind (readStoredAugmentedExitArc data v) fun arc=>
      Comp.bind (readStoredAugmentedExitArcs rest) fun tail=>Comp.emit .arrayWrite (arc::tail)

@[simp] theorem readStoredAugmentedExitArcs_val (vertices : List {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedExitArcs data vertices).val=vertices.map (fun v=>(readStoredAugmentedExitArc data v).val) := by
  induction vertices with
  | nil=>rfl
  | cons v rest ih=>simp only [readStoredAugmentedExitArcs,Comp.bind_val',Comp.emit_val,List.map_cons,ih]

@[simp] theorem readStoredAugmentedExitArcs_cost (vertices : List {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedExitArcs data vertices).cost=17*vertices.length := by
  induction vertices with
  | nil=>rfl
  | cons v rest ih=>simp only [readStoredAugmentedExitArcs,Comp.bind_cost',Comp.emit_cost,
      readStoredAugmentedExitArc_cost,Comp.emit_val,ih,List.length_cons];omega

noncomputable def buildStoredAugmentedExitArcs : Comp (List (StoredAugmentedArc data)) :=
  readStoredAugmentedExitArcs data (data.nonpivots.attach.map fun v=>
    ⟨v.val,(data.nonpivots_complete v.val).mp v.property⟩)

theorem buildStoredAugmentedExitArcs_cost : (buildStoredAugmentedExitArcs data).cost≤17*G.n := by
  have hl : data.nonpivots.length≤G.n := by simpa only [Fintype.card_fin] using data.nonpivots_nodup.length_le_card
  simp only [buildStoredAugmentedExitArcs,readStoredAugmentedExitArcs_cost,List.length_map,List.length_attach]
  omega

theorem buildStoredAugmentedExitArcs_complete (v : {v : Fin G.n //v∉D.A}) :
    (readStoredAugmentedExitArc data v).val∈(buildStoredAugmentedExitArcs data).val := by
  rw [buildStoredAugmentedExitArcs,readStoredAugmentedExitArcs_val]
  apply List.mem_map.mpr
  refine ⟨v,?_,rfl⟩
  apply List.mem_map.mpr
  refine ⟨⟨v.val,(data.nonpivots_complete v.val).mpr v.property⟩,List.mem_attach _ _,?_⟩
  rfl
end SSSP.Outer
