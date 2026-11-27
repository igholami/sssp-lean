import SSSP.Local.RuntimeAttachmentNaming
import SSSP.Primitives.BucketConstruction
import SSSP.Primitives.MedianPruningKernel

/-! Group actual cached block scales by their retained LCA name identifiers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def collectBlockAlignmentRecords {states edges keys blocks : ℕ}
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys)) (scales : Fin blocks →ℝ) :
    List (Fin blocks) →Comp (List (Fin keys×ℝ×Fin blocks))
  | [] =>Comp.pure []
  | B::rest =>
    Comp.bind (Comp.emit .arrayRead (names B)) fun entry =>
    Comp.bind (Comp.emit .branch entry) fun active =>
      match active with
      | none =>collectBlockAlignmentRecords names scales rest
      | some attachment =>
        Comp.bind (Comp.emit .arrayRead attachment.2.1) fun name =>
        Comp.bind (Comp.emit .arrayRead (scales B)) fun scale =>
        Comp.bind (Comp.emitN .arrayWrite 3 (name,scale,B)) fun record =>
        Comp.bind (collectBlockAlignmentRecords names scales rest) fun tail =>
          Comp.emit .arrayWrite (record::tail)

@[simp] theorem collectBlockAlignmentRecords_val {states edges keys blocks : ℕ}
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys)) (scales : Fin blocks →ℝ)
    (todo : List (Fin blocks)) :
    (collectBlockAlignmentRecords names scales todo).val=todo.filterMap
      (fun B =>(names B).map (fun attachment =>(attachment.2.1,scales B,B))) := by
  induction todo with
  | nil =>rfl
  | cons B rest ih =>
    simp only [collectBlockAlignmentRecords,Comp.bind_val',Comp.emit_val,List.filterMap_cons]
    cases names B <;> simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih,Option.map_none,
      Option.map_some,List.cons_append,List.nil_append]

 theorem collectBlockAlignmentRecords_cost {states edges keys blocks : ℕ}
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys)) (scales : Fin blocks →ℝ)
    (todo : List (Fin blocks)) :
    (collectBlockAlignmentRecords names scales todo).cost≤8*todo.length := by
  induction todo with
  | nil =>rfl
  | cons B rest ih =>
    simp only [collectBlockAlignmentRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases names B <;> simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
      Comp.emitN_val,List.length_cons] <;> omega

 theorem collectBlockAlignmentRecords_mem {states edges keys blocks : ℕ}
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys)) (scales : Fin blocks →ℝ)
    (todo : List (Fin blocks)) (key : Fin keys) (scale : ℝ) (B : Fin blocks) :
    (key,scale,B)∈(collectBlockAlignmentRecords names scales todo).val ↔
      B∈todo ∧(names B).map (fun attachment =>attachment.2.1)=some key ∧scale=scales B := by
  rw [collectBlockAlignmentRecords_val]
  simp only [List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨C,hC,⟨attachment,ha,he⟩⟩
    have hB : C=B :=congrArg (fun r : Fin keys×ℝ×Fin blocks =>r.2.2) he
    have hk : attachment.2.1=key :=congrArg Prod.fst he
    have hs : scales C=scale :=congrArg (fun r : Fin keys×ℝ×Fin blocks =>r.2.1) he
    subst C
    exact ⟨hC,⟨attachment,ha,hk⟩,hs.symm⟩
  · rintro ⟨hB,⟨attachment,ha,hk⟩,hs⟩
    exact ⟨B,hB,attachment,ha,by rw [hk,hs]⟩

structure BlockAlignmentGroups {states edges keys blocks : ℕ}
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys)) (scales : Fin blocks →ℝ) where
  groups : Fin keys →List (MedianRecord blocks)
  mem : ∀key scale B,(scale,B)∈groups key ↔
    (names B).map (fun attachment =>attachment.2.1)=some key ∧scale=scales B
  size : ((List.finRange keys).map (fun key =>(groups key).length)).sum≤blocks

noncomputable def buildBlockAlignmentGroups {states edges keys blocks : ℕ}
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys)) (scales : Fin blocks →ℝ) :
    Comp (BlockAlignmentGroups names scales) := by
  let records:=collectBlockAlignmentRecords names scales (List.finRange blocks)
  let buckets:=buildBuckets Prod.fst Prod.snd records.val
  have hmem : ∀key scale B,(scale,B)∈buckets.val key ↔
      (names B).map (fun attachment =>attachment.2.1)=some key ∧scale=scales B :=by
    intro key scale B
    rw [buildBuckets_mem]
    constructor
    · rintro ⟨⟨other,value,C⟩,hr,hkey,hpair⟩
      change other=key at hkey
      have hscale : value=scale :=congrArg Prod.fst hpair
      have hB : C=B :=congrArg Prod.snd hpair
      subst other value C
      exact ((collectBlockAlignmentRecords_mem names scales _ key scale B).mp hr).2
    · intro h
      exact ⟨(key,scale,B),(collectBlockAlignmentRecords_mem names scales _ key scale B).mpr
        ⟨List.mem_finRange B,h⟩,rfl,rfl⟩
  have hlen : records.val.length≤blocks :=by
    rw [collectBlockAlignmentRecords_val]
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have hsize : ((List.finRange keys).map (fun key =>(buckets.val key).length)).sum≤blocks :=by
    rw [←List.ofFn_eq_map,List.sum_ofFn]
    change (∑ key : Fin keys,((buildBuckets Prod.fst Prod.snd records.val).val key).length)≤blocks
    simp only [buildBuckets_val]
    exact (bucket_sum_length Prod.fst Prod.snd records.val).le.trans hlen
  exact {val:=⟨buckets.val,hmem,hsize⟩,trace:=records.trace++buckets.trace}

 theorem buildBlockAlignmentGroups_cost {states edges keys blocks : ℕ}
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys)) (scales : Fin blocks →ℝ) :
    (buildBlockAlignmentGroups names scales).cost≤keys+12*blocks := by
  have hc:=collectBlockAlignmentRecords_cost names scales (List.finRange blocks)
  have hb:=buildBuckets_cost Prod.fst Prod.snd (collectBlockAlignmentRecords names scales (List.finRange blocks)).val
  have hl : (collectBlockAlignmentRecords names scales (List.finRange blocks)).val.length≤blocks :=by
    rw [collectBlockAlignmentRecords_val]
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  simp only [List.length_finRange] at hc
  unfold buildBlockAlignmentGroups
  simp only [Comp.cost,List.length_append]
  change (collectBlockAlignmentRecords names scales (List.finRange blocks)).cost+
    (buildBuckets Prod.fst Prod.snd (collectBlockAlignmentRecords names scales (List.finRange blocks)).val).cost≤_
  omega

 theorem BlockAlignmentGroups.max_size {states edges keys blocks : ℕ}
    {names : Fin blocks →Option (NamedAttachmentRecord states edges keys)} {scales : Fin blocks →ℝ}
    (data : BlockAlignmentGroups names scales) (key : Fin keys) : (data.groups key).length≤blocks := by
  have hle : (data.groups key).length≤∑name : Fin keys,(data.groups name).length :=
    Finset.single_le_sum (f:=fun name : Fin keys =>(data.groups name).length)
      (fun name hn =>Nat.zero_le _) (Finset.mem_univ key)
  have hs:=data.size
  rw [←List.ofFn_eq_map,List.sum_ofFn] at hs
  omega

end SSSP.Local
