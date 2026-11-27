import SSSP.Local.RuntimeNamedBlockBounds
import SSSP.Local.StoredAlignmentMask

/-! Compute local block cutoffs from retained scales, alignment flags and
support windows. Aligned nonsingleton blocks use an actual bounded grid
search; all other blocks copy their stored scale. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

abbrev RuntimeAlignmentMask (p : RuntimeNamedSupportPrelude G T data computed) :=
  {mask : Fin computed.prepared.partition.size→Bool //
    ∀B,mask B=true ↔∃key,(B,true)∈p.alignment.flags key}

structure StoredLocalCutoff (p : RuntimeNamedSupportPrelude G T data computed)
    (mask : RuntimeAlignmentMask p) (B : Fin computed.prepared.partition.size) where
  classID : Option (Fin p.grid.grid.len)
  value : ℝ
  active : classID.isSome=(decide (2≤(computed.trees B).block.graph.n)&&mask.val B)
  le_scale : value≤(p.scales B).val
  unaligned : classID=none →value=(p.scales B).val
  aligned : ∀i,classID=some i →value=p.grid.grid.base i ∧(p.scales B).val<2*value

noncomputable def readStoredLocalCutoff (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (mask : RuntimeAlignmentMask p) (B : Fin computed.prepared.partition.size) :
    Comp (StoredLocalCutoff p mask B) := by
  let size:=Comp.emit .arrayRead (computed.trees B).block.graph.n
  let ns:=Comp.emit .wordCmp (decide (2≤size.val))
  let flag:=Comp.emit .arrayRead (mask.val B)
  let active:=Comp.emit .wordBit (ns.val&&flag.val)
  let branch:=Comp.emit .branch active.val
  let scale:=Comp.emit .arrayRead (p.scales B).val
  let run : Comp (StoredLocalCutoff p mask B) :=if ha : branch.val=true then by
      have hns : 2≤(computed.trees B).block.graph.n :=by
        have hh:=Bool.and_eq_true_iff.mp ha
        exact of_decide_eq_true hh.1
      have hm : mask.val B=true :=(Bool.and_eq_true_iff.mp ha).2
      let entry:=Comp.emit .arrayRead (p.blockNames B)
      let entryBranch:=Comp.emit .branch entry.val
      let named : Comp (StoredLocalCutoff p mask B) :=match he : entryBranch.val with
      | none =>by
        have hn : p.blockNames B=none :=he
        exact False.elim (by
          obtain ⟨key,hkey⟩:=(mask.property B).mp hm
          have hnamed:=p.alignment.named key B true hkey
          rw [hn] at hnamed
          cases hnamed)
      | some (record,name,keyValue) =>by
        have hn : p.blockNames B=some (record,name,keyValue) :=he
        have hflag : (B,true)∈p.alignment.flags name :=by
          obtain ⟨key,hkey⟩:=(mask.property B).mp hm
          have hnamed:=p.alignment.named key B true hkey
          have hname : name=key :=by simpa only [hn,Option.map_some,Option.some.injEq] using hnamed
          rw [hname]
          exact hkey
        have hsupport:=p.aligned_scale_support hmst hlarge B record name keyValue hn hns hflag
        have hv : name∈p.supports.map NamedSupportRow.name :=hsupport.choose
        have hw:=hsupport.choose_spec
        let classified:=classifyCachedFramedWeight p.catalogue p.grid.grid (26*L G.n)
          p.grid.frames name hv scale.val hw
        let lower:=Comp.emit .arrayRead (p.grid.grid.base classified.val.val)
        let stored:=Comp.emitN .arrayWrite 2 (some classified.val.val,lower.val)
        exact {
          val:={
            classID:=stored.val.1
            value:=stored.val.2
            active:=by exact ha.symm
            le_scale:=classified.val.property.1
            unaligned:=by intro h;cases h
            aligned:=by
              intro i hi
              have hh : classified.val.val=i :=Option.some.inj hi
              exact ⟨congrArg p.grid.grid.base hh,classified.val.property.2⟩ }
          trace:=classified.trace++lower.trace++stored.trace }
      exact {val:=named.val,trace:=entry.trace++entryBranch.trace++named.trace}
    else by
      let stored:=Comp.emitN .arrayWrite 2 ((none : Option (Fin p.grid.grid.len)),scale.val)
      exact {
        val:={
          classID:=stored.val.1
          value:=stored.val.2
          active:=by
            have hh : (decide (2≤(computed.trees B).block.graph.n)&&mask.val B)=false :=Bool.eq_false_iff.mpr ha
            exact hh.symm
          le_scale:=le_refl _
          unaligned:=by intro _;rfl
          aligned:=by intro i hi;cases hi }
        trace:=stored.trace }
  exact {val:=run.val,trace:=size.trace++ns.trace++flag.trace++active.trace++branch.trace++scale.trace++run.trace}

noncomputable def buildStoredLocalCutoffs (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    Comp (Σmask : RuntimeAlignmentMask p,∀B,StoredLocalCutoff p mask B) :=
  Comp.bind (buildStoredAlignmentMask p.alignment) fun mask =>
    Comp.bind (buildDependentTable (readStoredLocalCutoff p hmst hlarge mask)) fun cutoffs =>
      Comp.pure ⟨mask,cutoffs⟩


theorem readStoredLocalCutoff_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (mask : RuntimeAlignmentMask p) (B : Fin computed.prepared.partition.size) :
    (readStoredLocalCutoff p hmst hlarge mask B).cost≤
      40+32*(Nat.clog 2 (26*L G.n+2)+1) := by
  unfold readStoredLocalCutoff
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · rename_i ha
    split
    · contradiction
    · rename_i record name keyValue hn
      have hns : 2≤(computed.trees B).block.graph.n :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
      have hm : mask.val B=true :=(Bool.and_eq_true_iff.mp ha).2
      have hflag : (B,true)∈p.alignment.flags name :=by
        obtain ⟨key,hkey⟩:=(mask.property B).mp hm
        have hnamed:=p.alignment.named key B true hkey
        have hname : name=key :=by simpa only [hn,Option.map_some,Option.some.injEq] using hnamed
        rw [hname]
        exact hkey
      have hsupport:=p.aligned_scale_support hmst hlarge B record name keyValue hn hns hflag
      have hv : name∈p.supports.map NamedSupportRow.name :=hsupport.choose
      have hw:=hsupport.choose_spec
      have hc:=classifyCachedFramedWeight_cost p.catalogue p.grid.grid (26*L G.n)
        p.grid.frames name hv (p.scales B).val hw
      change (classifyCachedFramedWeight p.catalogue p.grid.grid (26*L G.n)
        p.grid.frames name hv (p.scales B).val hw).trace.length≤_ at hc
      simp only [List.length_append,Comp.emitN,List.length_replicate,List.length_cons,List.length_nil]
      omega
  · simp only [Comp.emitN,List.length_replicate]
    omega

theorem buildStoredLocalCutoffs_cost (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildStoredLocalCutoffs p hmst hlarge).cost≤p.index.size+
      (47+32*(Nat.clog 2 (26*L G.n+2)+1))*computed.prepared.partition.size := by
  have hm:=buildStoredAlignmentMask_cost p.alignment
  let mask:=(buildStoredAlignmentMask p.alignment).val
  have ht : (buildDependentTable (readStoredLocalCutoff p hmst hlarge mask)).cost≤
      (42+32*(Nat.clog 2 (26*L G.n+2)+1))*computed.prepared.partition.size :=by
    rw [buildDependentTable_cost]
    have hg : ∀vs : List (Fin computed.prepared.partition.size),
        (vs.map (fun B =>(readStoredLocalCutoff p hmst hlarge mask B).cost)).sum≤
          (40+32*(Nat.clog 2 (26*L G.n+2)+1))*vs.length :=by
      intro vs
      induction vs with
      | nil =>rfl
      | cons B rest ih =>
        have hh:=readStoredLocalCutoff_cost p hmst hlarge mask B
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        nlinarith
    have hs:=hg (List.finRange computed.prepared.partition.size)
    rw [List.length_finRange] at hs
    nlinarith
  simp only [buildStoredLocalCutoffs,Comp.bind_cost',Comp.pure_cost]
  change (buildStoredAlignmentMask p.alignment).cost+
    ((buildDependentTable (readStoredLocalCutoff p hmst hlarge mask)).cost+0)≤_
  nlinarith

end SSSP.Local
