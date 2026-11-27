import SSSP.Outer.StoredAugmentedExitArcs
import SSSP.Local.StateCopyArrays
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

noncomputable def makeStoredAugmentedEnterArc (z : StateVertex (outerRadialParams D cert hmst))
    (hn : z.val.1∉D.A) (hi : z.val.2.isInward=true) : Comp (StoredAugmentedArc data) := by
  let source:=data.readOrdinary z.val.1 z.val.2 z.property
  let target:=data.readTreeIn ⟨z.val.1,hn⟩
  let zero:=Comp.emit .realZero (0:ℝ)
  let arc : StoredAugmentedArc data:={
    source:=source.val.val
    target:=target.val.val
    kind:=.enterTreeIn
    length:=zero.val
    valid:=by
      rw [source.val.property,target.val.property,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact ⟨z,⟨z.val.1,hn⟩,rfl,rfl,rfl,hi⟩
    length_eq:=rfl }
  let out:=Comp.emitN .arrayWrite 4 arc
  exact {val:=out.val,trace:=source.trace++target.trace++zero.trace++out.trace}

@[simp] theorem makeStoredAugmentedEnterArc_cost (z : StateVertex (outerRadialParams D cert hmst))
    (hn : z.val.1∉D.A) (hi : z.val.2.isInward=true) : (makeStoredAugmentedEnterArc data z hn hi).cost=14 := by
  simp only [makeStoredAugmentedEnterArc,Comp.cost,List.length_append]
  change (data.readOrdinary z.val.1 z.val.2 z.property).cost+(data.readTreeIn ⟨z.val.1,hn⟩).cost+1+4=14
  erw [StoredAugmentedStatePacking.readOrdinary_cost,StoredAugmentedStatePacking.readTreeIn_cost]

/-- Read the stored state fields and actual pivot flags before testing whether
an ordinary state contributes an inward-to-special zero arc. -/
noncomputable def checkStoredAugmentedEnterArc (tables : AuxEdgeTables D cert)
    (z : StateVertex (outerRadialParams D cert hmst)) : Comp (Option (StoredAugmentedArc data)) := by
  let fields:=Comp.emitN .arrayRead 3 (z.val.1,z.val.2,tables.pivots z.val.1)
  let inward:=Comp.emit .wordCmp fields.val.2.1.isInward
  let pivotBranch:=Comp.emit .branch fields.val.2.2
  let inwardBranch:=Comp.emit .branch inward.val
  let finish : Comp (Option (StoredAugmentedArc data)):=
    if hp:pivotBranch.val=true then Comp.pure none else
      if hi:inwardBranch.val=true then
        have hn : z.val.1∉D.A:=fun h=>hp ((tables.pivots_correct z.val.1).mpr h)
        let arc:=makeStoredAugmentedEnterArc data z hn hi
        {val:=some arc.val,trace:=arc.trace}
      else Comp.pure none
  exact {val:=finish.val,trace:=fields.trace++inward.trace++pivotBranch.trace++inwardBranch.trace++finish.trace}

theorem checkStoredAugmentedEnterArc_cost (tables : AuxEdgeTables D cert)
    (z : StateVertex (outerRadialParams D cert hmst)) : (checkStoredAugmentedEnterArc data tables z).cost≤20 := by
  unfold checkStoredAugmentedEnterArc
  simp only [Comp.cost,List.length_append]
  change 3+1+1+1+(
    if hp:tables.pivots z.val.1=true then Comp.pure none else
      if hi:z.val.2.isInward=true then
        ({val:=some (makeStoredAugmentedEnterArc data z (fun h=>hp ((tables.pivots_correct z.val.1).mpr h)) hi).val,
          trace:=(makeStoredAugmentedEnterArc data z (fun h=>hp ((tables.pivots_correct z.val.1).mpr h)) hi).trace} : Comp (Option (StoredAugmentedArc data)))
      else Comp.pure none).cost≤20
  split_ifs with hp hi
  · change 6≤20
    omega
  · have hc:=makeStoredAugmentedEnterArc_cost data z
      (fun h=>hp ((tables.pivots_correct z.val.1).mpr h)) hi
    change 3+1+1+1+(makeStoredAugmentedEnterArc data z
      (fun h=>hp ((tables.pivots_correct z.val.1).mpr h)) hi).cost≤20
    omega
  · change 6≤20
    omega

theorem checkStoredAugmentedEnterArc_present (tables : AuxEdgeTables D cert)
    (z : StateVertex (outerRadialParams D cert hmst)) (hn : z.val.1∉D.A) (hi : z.val.2.isInward=true) :
    (checkStoredAugmentedEnterArc data tables z).val=some (makeStoredAugmentedEnterArc data z hn hi).val := by
  have hp : tables.pivots z.val.1≠true:=fun h=>hn ((tables.pivots_correct _).mp h)
  simp only [checkStoredAugmentedEnterArc,Comp.emitN_val,Comp.emit_val,hp,hi,Bool.false_eq_true,↓reduceDIte]

noncomputable def scanStoredAugmentedEnterArcs (tables : AuxEdgeTables D cert) :
    List (StateVertex (outerRadialParams D cert hmst))→Comp (List (StoredAugmentedArc data))
  | []=>Comp.pure []
  | z::rest=>Comp.bind (checkStoredAugmentedEnterArc data tables z) fun result=>
      Comp.bind (Comp.emit .branch result) fun result=>
      Comp.bind (scanStoredAugmentedEnterArcs tables rest) fun tail=>
        match result with
        | none=>Comp.pure tail
        | some arc=>Comp.emit .arrayWrite (arc::tail)

theorem scanStoredAugmentedEnterArcs_mem (tables : AuxEdgeTables D cert)
    (vertices : List (StateVertex (outerRadialParams D cert hmst)))
    (z : StateVertex (outerRadialParams D cert hmst)) (hz : z∈vertices)
    (hn : z.val.1∉D.A) (hi : z.val.2.isInward=true) :
    (makeStoredAugmentedEnterArc data z hn hi).val∈(scanStoredAugmentedEnterArcs data tables vertices).val := by
  induction vertices with
  | nil=>cases hz
  | cons v rest ih=>
    simp only [scanStoredAugmentedEnterArcs,Comp.bind_val',Comp.emit_val]
    rcases List.mem_cons.mp hz with he|ht
    · subst v
      rw [checkStoredAugmentedEnterArc_present data tables z hn hi]
      simp only [Comp.emit_val,List.mem_cons_self]
    · have hh:=ih ht
      cases (checkStoredAugmentedEnterArc data tables v).val <;> simp only [Comp.pure_val,Comp.emit_val]
      · exact hh
      · exact List.mem_cons_of_mem _ hh

theorem scanStoredAugmentedEnterArcs_cost (tables : AuxEdgeTables D cert)
    (vertices : List (StateVertex (outerRadialParams D cert hmst))) :
    (scanStoredAugmentedEnterArcs data tables vertices).cost≤22*vertices.length := by
  induction vertices with
  | nil=>rfl
  | cons z rest ih=>
    have hc:=checkStoredAugmentedEnterArc_cost data tables z
    simp only [scanStoredAugmentedEnterArcs,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
    cases h:(checkStoredAugmentedEnterArc data tables z).val <;>
      simp only [h,Comp.pure_cost,Comp.emit_cost,List.length_cons] <;> omega

noncomputable def buildStoredAugmentedEnterArcs (tables : AuxEdgeTables D cert) :
    Comp (List (StoredAugmentedArc data)) :=
  Comp.bind (decodeStateCopies (outerRadialParams D cert hmst) ordinary.copies) fun states=>
    scanStoredAugmentedEnterArcs data tables states

theorem buildStoredAugmentedEnterArcs_cost (tables : AuxEdgeTables D cert) :
    (buildStoredAugmentedEnterArcs data tables).cost≤96*G.n := by
  have hd:=decodeStateCopies_cost (outerRadialParams D cert hmst) ordinary.copies
  have hs:=scanStoredAugmentedEnterArcs_cost data tables
    (decodeStateCopies (outerRadialParams D cert hmst) ordinary.copies).val
  have hl : (decodeStateCopies (outerRadialParams D cert hmst) ordinary.copies).val.length=ordinary.copies.ids.length := by
    simp only [decodeStateCopies,decodeStateCopiesAux_val,List.length_map,List.length_attach]
  have hn : ordinary.copies.ids.length≤G.n*4 := by
    have h:=ordinary.copies.nodup.length_le_card
    simp only [Fintype.card_fin] at h
    change ordinary.copies.ids.length≤G.n*4 at h
    exact h
  rw [buildStoredAugmentedEnterArcs,Comp.bind_cost']
  omega
theorem buildStoredAugmentedEnterArcs_complete (tables : AuxEdgeTables D cert)
    (z : StateVertex (outerRadialParams D cert hmst)) (hn : z.val.1∉D.A) (hi : z.val.2.isInward=true) :
    (makeStoredAugmentedEnterArc data z hn hi).val∈(buildStoredAugmentedEnterArcs data tables).val := by
  rw [buildStoredAugmentedEnterArcs,Comp.bind_val']
  exact scanStoredAugmentedEnterArcs_mem data tables _ z
    (decodeStateCopies_complete _ ordinary.copies z) hn hi
end SSSP.Outer
