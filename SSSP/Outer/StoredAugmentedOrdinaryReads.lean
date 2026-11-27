import SSSP.Outer.StoredAugmentedStateReads
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (ordinary : DenseStatePacking (outerRadialParams D cert hmst))

/-- Encode a physical vertex/copy-kind by a two-bit shift and an addition,
then read the actual packed ordinary-state forward table. -/
noncomputable def readStoredOuterOrdinaryCopy (v : Fin G.n) (kind : CopyKind)
    (hv : (outerRadialParams D cert hmst).isValidCopy v kind=true) :
    Comp {i : Fin ordinary.arrays.inverse.size //
      i=ordinary.index ⟨(v,kind),hv⟩} := by
  let shifted:=Comp.emit .wordShift (4*v.val)
  let encoded:=Comp.emit .wordAdd ((copyKindEquiv kind).val+shifted.val)
  have hb : encoded.val<G.n*4 := by
    have hk:=(copyKindEquiv kind).isLt
    have hvn:=v.isLt
    change (copyKindEquiv kind).val+4*v.val<G.n*4
    omega
  let raw : Fin (G.n*4):=⟨encoded.val,hb⟩
  have he : raw=rawStateEquiv G.n (v,kind):=rfl
  have hm : raw∈ordinary.copies.ids := by
    apply (ordinary.copies.complete raw).mpr
    change (outerRadialParams D cert hmst).isValidCopy
      ((rawStateEquiv G.n).symm raw).1 ((rawStateEquiv G.n).symm raw).2=true
    rw [he,Equiv.symm_apply_apply]
    exact hv
  let run:=readPackedVertex ordinary.arrays raw hm
  have hi : run.val.val=ordinary.index ⟨(v,kind),hv⟩ := by
    rw [ordinary.index_eq]
    change run.val.val=ordinary.arrays.identifier (rawStateEquiv G.n (v,kind)) (he ▸ hm)
    simpa only [he] using run.val.property
  exact {val:=⟨run.val.val,hi⟩,trace:=shifted.trace++encoded.trace++run.trace}

@[simp] theorem readStoredOuterOrdinaryCopy_cost (v : Fin G.n) (kind : CopyKind)
    (hv : (outerRadialParams D cert hmst).isValidCopy v kind=true) :
    (readStoredOuterOrdinaryCopy ordinary v kind hv).cost=5 := by
  simp only [readStoredOuterOrdinaryCopy,Comp.cost,List.length_append]
  change 1+1+(readPackedVertex ordinary.arrays _ _).cost=5
  erw [readPackedVertex_cost]
end SSSP.Outer
