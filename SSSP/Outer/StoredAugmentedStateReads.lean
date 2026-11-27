import SSSP.Outer.StoredAugmentedStatePacking
import SSSP.Primitives.PackedVertexReads
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  (data : StoredAugmentedStatePacking D cert hmst ordinary)

abbrev StoredAugmentedStatePacking.size : ℕ:=ordinary.arrays.inverse.size+(data.special.inverse.size+data.special.inverse.size)

theorem StoredAugmentedStatePacking.size_le : data.size≤6*G.n := by
  have ho : ordinary.arrays.inverse.size≤4*G.n := by
    have he:=Fintype.card_congr ordinary.index
    simp only [Fintype.card_fin] at he
    rw [←he]
    exact (outerRadialParams D cert hmst).card_stateVertex_le
  have hs : data.special.inverse.size=data.nonpivots.length := by
    simpa only [Array.length_toList] using congrArg List.length data.special.inverse_eq
  have hn : data.nonpivots.length≤G.n := by
    simpa only [Fintype.card_fin] using data.nonpivots_nodup.length_le_card
  change ordinary.arrays.inverse.size+(data.special.inverse.size+data.special.inverse.size)≤_
  omega

theorem StoredAugmentedStatePacking.treeIn_val (v : {v : Fin G.n //v∉D.A}) :
    (data.index (.treeIn v)).val=ordinary.arrays.inverse.size+
      (data.special.identifier v.val ((data.nonpivots_complete v.val).mpr v.property)).val := by
  rw [data.index_eq]
  rfl

theorem StoredAugmentedStatePacking.treeOut_val (v : {v : Fin G.n //v∉D.A}) :
    (data.index (.treeOut v)).val=ordinary.arrays.inverse.size+(data.special.inverse.size+
      (data.special.identifier v.val ((data.nonpivots_complete v.val).mpr v.property)).val) := by
  rw [data.index_eq]
  rfl

/-- Actual special owner-tree state lookup is a packed cache read and an offset
addition, rather than a semantic finite-type enumeration. -/
noncomputable def StoredAugmentedStatePacking.readTreeIn (v : {v : Fin G.n //v∉D.A}) :
    Comp {i : Fin data.size //i=data.index (.treeIn v)} := by
  let id:=readPackedVertex data.special v.val ((data.nonpivots_complete v.val).mpr v.property)
  let shifted:=Comp.emit .wordAdd (ordinary.arrays.inverse.size+id.val.val.val)
  have hb : shifted.val<data.size := by
    have hi:=id.val.val.isLt
    change ordinary.arrays.inverse.size+id.val.val.val<ordinary.arrays.inverse.size+(data.special.inverse.size+data.special.inverse.size)
    omega
  have he : (⟨shifted.val,hb⟩ : Fin data.size)=data.index (.treeIn v) := by
    apply Fin.ext
    rw [data.treeIn_val]
    change ordinary.arrays.inverse.size+id.val.val.val=_
    rw [id.val.property]
  exact {val:=⟨⟨shifted.val,hb⟩,he⟩,trace:=id.trace++shifted.trace}

noncomputable def StoredAugmentedStatePacking.readTreeOut (v : {v : Fin G.n //v∉D.A}) :
    Comp {i : Fin data.size //i=data.index (.treeOut v)} := by
  let id:=readPackedVertex data.special v.val ((data.nonpivots_complete v.val).mpr v.property)
  let inner:=Comp.emit .wordAdd (data.special.inverse.size+id.val.val.val)
  let shifted:=Comp.emit .wordAdd (ordinary.arrays.inverse.size+inner.val)
  have hb : shifted.val<data.size := by
    have hi:=id.val.val.isLt
    change ordinary.arrays.inverse.size+(data.special.inverse.size+id.val.val.val)<ordinary.arrays.inverse.size+(data.special.inverse.size+data.special.inverse.size)
    omega
  have he : (⟨shifted.val,hb⟩ : Fin data.size)=data.index (.treeOut v) := by
    apply Fin.ext
    rw [data.treeOut_val]
    change ordinary.arrays.inverse.size+(data.special.inverse.size+id.val.val.val)=_
    rw [id.val.property]
  exact {val:=⟨⟨shifted.val,hb⟩,he⟩,trace:=id.trace++inner.trace++shifted.trace}

@[simp] theorem StoredAugmentedStatePacking.readTreeIn_cost (v : {v : Fin G.n //v∉D.A}) :
    (data.readTreeIn v).cost=4 := by
  simp only [StoredAugmentedStatePacking.readTreeIn,Comp.cost,List.length_append]
  change (readPackedVertex data.special v.val _).cost+1=4
  rw [readPackedVertex_cost]

@[simp] theorem StoredAugmentedStatePacking.readTreeOut_cost (v : {v : Fin G.n //v∉D.A}) :
    (data.readTreeOut v).cost=5 := by
  simp only [StoredAugmentedStatePacking.readTreeOut,Comp.cost,List.length_append]
  change (readPackedVertex data.special v.val _).cost+1+1=5
  rw [readPackedVertex_cost]
end SSSP.Outer
