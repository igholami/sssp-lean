import SSSP.Outer.StoredAugmentedStateReads
import SSSP.Local.PreparedRuntimeRadialGraph
import SSSP.Primitives.StoredFinSum
import SSSP.Primitives.DependentTable
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
  (data : StoredAugmentedStatePacking D cert hmst input.packing)

 theorem StoredAugmentedStatePacking.ordinary_val (z : StateVertex (outerRadialParams D cert hmst)) :
    (data.index (.ord z)).val=(input.packing.index z).val := by
  rw [data.index_eq]
  rfl

noncomputable def readAugmentedOrdinaryProjection (i : Fin data.size)
    (j : Fin input.packing.arrays.inverse.size)
    (hi : Fin.castAdd (data.special.inverse.size+data.special.inverse.size) j=i) :
    Comp {v : Fin G.n //v=augPhys D cert hmst (data.index.symm i)} := by
  let run:=Comp.emit .arrayRead (input.physical j)
  have hstate : data.index (.ord (input.packing.index.symm j))=i := by
    apply Fin.ext
    rw [data.ordinary_val,Equiv.apply_symm_apply]
    exact congrArg Fin.val hi
  have hv : run.val=augPhys D cert hmst (data.index.symm i) := by
    rw [←hstate,Equiv.symm_apply_apply]
    exact input.physical_eq j
  exact {val:=⟨run.val,hv⟩,trace:=run.trace}

noncomputable def readAugmentedInProjection (i : Fin data.size) (j : Fin data.special.inverse.size)
    (hi : i.val=input.packing.arrays.inverse.size+j.val) :
    Comp {v : Fin G.n //v=augPhys D cert hmst (data.index.symm i)} := by
  let run:=Comp.emit .arrayRead data.special.inverse[j.val]
  let v : {v : Fin G.n //v∉D.A}:=
    ⟨data.special.inverse[j.val],(data.nonpivots_complete _).mp (data.special.inverse_mem j)⟩
  have hp : data.special.identifier v.val (data.special.inverse_mem j)=j :=
    (data.special.equivSubtype data.nonpivots_nodup).apply_symm_apply j
  have hstate : data.index (.treeIn v)=i := by
    apply Fin.ext
    rw [data.treeIn_val,hp]
    exact hi.symm
  have hv : run.val=augPhys D cert hmst (data.index.symm i) := by
    rw [←hstate,Equiv.symm_apply_apply]
    rfl
  exact {val:=⟨run.val,hv⟩,trace:=run.trace}

noncomputable def readAugmentedOutProjection (i : Fin data.size) (j : Fin data.special.inverse.size)
    (hi : i.val=input.packing.arrays.inverse.size+(data.special.inverse.size+j.val)) :
    Comp {v : Fin G.n //v=augPhys D cert hmst (data.index.symm i)} := by
  let run:=Comp.emit .arrayRead data.special.inverse[j.val]
  let v : {v : Fin G.n //v∉D.A}:=
    ⟨data.special.inverse[j.val],(data.nonpivots_complete _).mp (data.special.inverse_mem j)⟩
  have hp : data.special.identifier v.val (data.special.inverse_mem j)=j :=
    (data.special.equivSubtype data.nonpivots_nodup).apply_symm_apply j
  have hstate : data.index (.treeOut v)=i := by
    apply Fin.ext
    rw [data.treeOut_val,hp]
    exact hi.symm
  have hv : run.val=augPhys D cert hmst (data.index.symm i) := by
    rw [←hstate,Equiv.symm_apply_apply]
    rfl
  exact {val:=⟨run.val,hv⟩,trace:=run.trace}

@[simp] theorem readAugmentedOrdinaryProjection_cost (i : Fin data.size)
    (j : Fin input.packing.arrays.inverse.size)
    (hi : Fin.castAdd (data.special.inverse.size+data.special.inverse.size) j=i) :
    (readAugmentedOrdinaryProjection input data i j hi).cost=1:=rfl
@[simp] theorem readAugmentedInProjection_cost (i : Fin data.size) (j : Fin data.special.inverse.size)
    (hi : i.val=input.packing.arrays.inverse.size+j.val) :
    (readAugmentedInProjection input data i j hi).cost=1:=rfl
@[simp] theorem readAugmentedOutProjection_cost (i : Fin data.size) (j : Fin data.special.inverse.size)
    (hi : i.val=input.packing.arrays.inverse.size+(data.special.inverse.size+j.val)) :
    (readAugmentedOutProjection input data i j hi).cost=1:=rfl

/-- Decode actual numeric segment addresses and read the ordinary physical
projection or the shared nonpivot inverse array. -/
noncomputable def readStoredAugmentedProjection (i : Fin data.size) :
    Comp {v : Fin G.n //v=augPhys D cert hmst (data.index.symm i)} := by
  let outer:=splitStoredFinSum (left:=input.packing.arrays.inverse.size)
    (right:=data.special.inverse.size+data.special.inverse.size) i
  let finish : Comp {v : Fin G.n //v=augPhys D cert hmst (data.index.symm i)}:=
    match ho:outer.val.val with
    | .inl j=>
      have hi:Fin.castAdd (data.special.inverse.size+data.special.inverse.size) j=i:=by
        simpa only [ho,finSumFinEquiv_apply_left] using outer.val.property
      readAugmentedOrdinaryProjection input data i j hi
    | .inr j=>
      let inner:=splitStoredFinSum (left:=data.special.inverse.size) (right:=data.special.inverse.size) j
      let leaf : Comp {v : Fin G.n //v=augPhys D cert hmst (data.index.symm i)}:=
        match hs:inner.val.val with
        | .inl k=>
          have hv:=congrArg Fin.val outer.val.property
          have hk:=congrArg Fin.val inner.val.property
          have hi:i.val=input.packing.arrays.inverse.size+k.val:=by
            simp only [ho,finSumFinEquiv_apply_right,Fin.val_natAdd] at hv
            simp only [hs,finSumFinEquiv_apply_left,Fin.val_castAdd] at hk
            omega
          readAugmentedInProjection input data i k hi
        | .inr k=>
          have hv:=congrArg Fin.val outer.val.property
          have hk:=congrArg Fin.val inner.val.property
          have hi:i.val=input.packing.arrays.inverse.size+(data.special.inverse.size+k.val):=by
            simp only [ho,finSumFinEquiv_apply_right,Fin.val_natAdd] at hv
            simp only [hs,finSumFinEquiv_apply_right,Fin.val_natAdd] at hk
            omega
          readAugmentedOutProjection input data i k hi
      {val:=leaf.val,trace:=inner.trace++leaf.trace}
  exact {val:=finish.val,trace:=outer.trace++finish.trace}
end SSSP.Outer
