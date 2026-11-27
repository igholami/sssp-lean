import SSSP.Local.RuntimeNamedThetaSupport

/-! Actual per-state classification from retained θ/name records. The finite
branch reads its name and value, resolves the packed support window, and runs
the bounded comparison search. Infinite states retain an absent class. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}

structure RuntimeThetaClass (p : RuntimeNamedSupportPrelude G T data computed)
    (v : Fin computed.prepared.packing.arrays.inverse.size) where
  classID : Option (Fin p.grid.grid.len)
  present : classID.isSome=decide (theta (localRadialParams G T data.decomp)
    (computed.prepared.packing.index.symm v)≠⊤)
  bounds : ∀i,classID=some i →
    (p.grid.grid.base i : WithTop ℝ) ≤ theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm v) ∧
    theta (localRadialParams G T data.decomp) (computed.prepared.packing.index.symm v) < (2*p.grid.grid.base i : ℝ)

noncomputable def classifyRuntimeTheta (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n)
    (v : Fin computed.prepared.packing.arrays.inverse.size) : Comp (RuntimeThetaClass p v) := by
  let entry:=Comp.emit .arrayRead (p.stateNames.names v)
  let branch:=Comp.emit .branch entry.val.isSome
  let run : Comp (RuntimeThetaClass p v) :=match he : entry.val with
    | none =>by
      have hp:=namedStateAttachment_present G T data.decomp p.stateNames v
      have hn : p.stateNames.names v=none :=he
      rw [hn] at hp
      exact Comp.pure ⟨none,hp,by intro i hi;cases hi⟩
    | some (record,name,key) =>by
      have hs : p.stateNames.names v=some (record,name,key) :=he
      have hn:=namedStateAttachment_bounds G T data.decomp hmst hlarge p.stateNames v record name key hs
      have hv : name∈p.supports.map NamedSupportRow.name :=p.positive_name name (by rw [hn.2.2.2];exact hn.1)
      have hw : p.catalogue.supports[(p.catalogue.nameIndex name hv).val].1 ≤ record.1 ∧
          record.1 ≤ p.catalogue.supports[(p.catalogue.nameIndex name hv).val].2 :=by
        obtain ⟨hv',hw⟩:=p.theta_support hmst hlarge v record name key hs
        exact hw
      let nameRead:=Comp.emit .arrayRead name
      let valueRead:=Comp.emit .arrayRead record.1
      let classified:=classifyCachedNamedWeight p.catalogue p.grid.grid (26*L G.n)
        (fun id =>(p.grid.frames id).window) nameRead.val hv valueRead.val hw
      let stored:=Comp.emit .arrayWrite (some classified.val.val)
      have hp:=namedStateAttachment_present G T data.decomp p.stateNames v
      rw [hs] at hp
      have ht:=(p.stateNames.found v record name key hs).2.1
      exact {
        val:= {
          classID:=stored.val
          present:=hp
          bounds:=by
            intro i hi
            have hi' : classified.val.val=i :=Option.some.inj hi
            rw [ht,←hi']
            exact ⟨by exact_mod_cast classified.val.property.1,by exact_mod_cast classified.val.property.2⟩ }
        trace:=nameRead.trace++valueRead.trace++classified.trace++stored.trace }
  exact {val:=run.val,trace:=entry.trace++branch.trace++run.trace}

noncomputable def buildRuntimeThetaClasses (p : RuntimeNamedSupportPrelude G T data computed)
    (hmst : T.IsMST) (hlarge : 2*(L G.n)^4 < G.n) :
    Comp (∀v,RuntimeThetaClass p v) :=
  buildDependentTable (classifyRuntimeTheta p hmst hlarge)

end SSSP.Local
