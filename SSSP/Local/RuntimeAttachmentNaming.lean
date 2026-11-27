import SSSP.Local.RuntimeAttachmentWitnesses
import SSSP.Local.NamedBottleneckQueries

/-! Follow each retained B₀ macro-edge ID to its actual pivot-tree LCA key. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

abbrev NamedAttachmentRecord (states edges keys : ℕ) :=ArgminOriginRecord states edges×Fin keys×ℝ

noncomputable def nameRuntimeAttachment {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b states blocks : ℕ} {D : OwnerDecomp G T b} (index : StoredOwnerBottleneck D 1)
    (attachments : Fin blocks →Option (ArgminOriginRecord states G.m)) (B : Fin blocks) :
    Comp (Option (NamedAttachmentRecord states G.m index.size)) :=
  Comp.bind (Comp.emit .arrayRead (attachments B)) fun entry =>
  Comp.bind (Comp.emit .branch entry) fun selected =>
    match selected with
    | none =>Comp.emit .arrayWrite none
    | some attachment =>
      Comp.bind (queryMacroBottleneckName index attachment.2.2.2) fun query =>
      Comp.bind (Comp.emit .branch query) fun named =>
        match named with
        | none =>Comp.emit .arrayWrite none
        | some pair =>Comp.emitN .arrayWrite 6 (some (attachment,pair.1,pair.2))

@[simp] theorem nameRuntimeAttachment_val {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b states blocks : ℕ} {D : OwnerDecomp G T b} (index : StoredOwnerBottleneck D 1)
    (attachments : Fin blocks →Option (ArgminOriginRecord states G.m)) (B : Fin blocks) :
    (nameRuntimeAttachment index attachments B).val=(attachments B).bind
      (fun attachment =>(queryMacroBottleneckName index attachment.2.2.2).val.map
        (fun pair =>(attachment,pair.1,pair.2))) := by
  simp only [nameRuntimeAttachment,Comp.bind_val',Comp.emit_val]
  cases hm : attachments B with
  | none =>rfl
  | some attachment =>
    simp only [Comp.bind_val',Comp.emit_val]
    change _=(queryMacroBottleneckName index attachment.2.2.2).val.map (fun pair =>(attachment,pair.1,pair.2))
    cases (queryMacroBottleneckName index attachment.2.2.2).val <;> rfl

theorem nameRuntimeAttachment_found {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b states blocks : ℕ} {D : OwnerDecomp G T b} (index : StoredOwnerBottleneck D 1)
    (attachments : Fin blocks →Option (ArgminOriginRecord states G.m)) (B : Fin blocks)
    (attachment : ArgminOriginRecord states G.m) (name : Fin index.size) (weight : ℝ) :
    (nameRuntimeAttachment index attachments B).val=some (attachment,name,weight) ↔
      attachments B=some attachment ∧
        (queryMacroBottleneckName index attachment.2.2.2).val=some (name,weight) := by
  rw [nameRuntimeAttachment_val]
  simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨record,hr,⟨⟨node,key⟩,hq,he⟩⟩
    have ha : record=attachment :=congrArg Prod.fst he
    have hn : node=name :=congrArg (fun r : NamedAttachmentRecord states G.m index.size =>r.2.1) he
    have hw : key=weight :=congrArg (fun r : NamedAttachmentRecord states G.m index.size =>r.2.2) he
    subst record node key
    exact ⟨hr,hq⟩
  · rintro ⟨ha,hq⟩
    exact ⟨attachment,ha,(name,weight),hq,rfl⟩

theorem nameRuntimeAttachment_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b states blocks : ℕ} {D : OwnerDecomp G T b} (index : StoredOwnerBottleneck D 1)
    (attachments : Fin blocks →Option (ArgminOriginRecord states G.m)) (B : Fin blocks) :
    (nameRuntimeAttachment index attachments B).cost ≤ 20*treeQueryOverhead+19 := by
  simp only [nameRuntimeAttachment,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases hm : attachments B with
  | none =>simp only [Comp.emit_cost];omega
  | some attachment =>
    have hc:=queryMacroBottleneckName_cost index attachment.2.2.2
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases (queryMacroBottleneckName index attachment.2.2.2).val <;>
      simp only [Comp.emit_cost,Comp.emitN_cost] <;> omega

noncomputable def readCertifiedNamedAttachment {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b states blocks : ℕ} {D : OwnerDecomp G T b} (index : StoredOwnerBottleneck D 1)
    (attachments : Fin blocks →Option (ArgminOriginRecord states G.m)) (B : Fin blocks) :
    Comp {entry : Option (NamedAttachmentRecord states G.m index.size) //
      entry=(nameRuntimeAttachment index attachments B).val} :=
  let run:=nameRuntimeAttachment index attachments B
  {val:=⟨run.val,rfl⟩,trace:=run.trace}

noncomputable def buildNamedAttachmentTable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b states blocks : ℕ} {D : OwnerDecomp G T b} (index : StoredOwnerBottleneck D 1)
    (attachments : Fin blocks →Option (ArgminOriginRecord states G.m)) :
    Comp {table : Fin blocks →Option (NamedAttachmentRecord states G.m index.size) //
      ∀B,table B=(nameRuntimeAttachment index attachments B).val} :=
  let rows:=buildDependentTable (readCertifiedNamedAttachment index attachments)
  {val:=⟨fun B =>(rows.val B).val,fun B =>(rows.val B).property⟩,trace:=rows.trace}

theorem buildNamedAttachmentTable_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b states blocks : ℕ} {D : OwnerDecomp G T b} (index : StoredOwnerBottleneck D 1)
    (attachments : Fin blocks →Option (ArgminOriginRecord states G.m)) :
    (buildNamedAttachmentTable index attachments).cost ≤ (20*treeQueryOverhead+21)*blocks := by
  change (buildDependentTable (readCertifiedNamedAttachment index attachments)).cost ≤ _
  rw [buildDependentTable_cost]
  have h : ((List.finRange blocks).map (fun B =>(readCertifiedNamedAttachment index attachments B).cost)).sum ≤
      ((List.finRange blocks).map (fun _ =>20*treeQueryOverhead+19)).sum :=by
    apply List.sum_le_sum
    intro B hb
    exact nameRuntimeAttachment_cost index attachments B
  simp only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul] at h
  nlinarith

end SSSP.Local
