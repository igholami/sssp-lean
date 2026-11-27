import SSSP.Outer.StoredAugmentedProjection
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (input : PreparedRuntimeRadialGraph (outerRadialParams D cert hmst))
  (data : StoredAugmentedStatePacking D cert hmst input.packing)

 theorem readStoredAugmentedProjection_cost (i : Fin data.size) :
    (readStoredAugmentedProjection input data i).cost≤7 := by
  have ho:=splitStoredFinSum_cost (left:=input.packing.arrays.inverse.size)
    (right:=data.special.inverse.size+data.special.inverse.size) i
  unfold readStoredAugmentedProjection
  simp only [Comp.cost,List.length_append]
  split
  · change (splitStoredFinSum (left:=input.packing.arrays.inverse.size)
      (right:=data.special.inverse.size+data.special.inverse.size) i).cost+1≤7
    omega
  · rename_i j hj
    have hi:=splitStoredFinSum_cost (left:=data.special.inverse.size) (right:=data.special.inverse.size) j
    split
    all_goals
      simp only [List.length_append]
      change (splitStoredFinSum (left:=input.packing.arrays.inverse.size)
        (right:=data.special.inverse.size+data.special.inverse.size) i).cost+
        ((splitStoredFinSum (left:=data.special.inverse.size) (right:=data.special.inverse.size) j).cost+1)≤7
      omega

/-- Materialize all augmented physical projection entries in a real allocated
cache; semantic `augPhys` occurs only in the result certificate. -/
noncomputable def buildStoredAugmentedProjection :
    Comp {projection : Fin data.size→Fin G.n // ∀i,projection i=augPhys D cert hmst (data.index.symm i)} :=
  let cache:=buildDependentTable (readStoredAugmentedProjection input data)
  {val:=⟨fun i=>(cache.val i).val,fun i=>(cache.val i).property⟩,trace:=cache.trace}

 theorem buildStoredAugmentedProjection_cost : (buildStoredAugmentedProjection input data).cost≤54*G.n := by
  have hc:=buildDependentTable_cost (readStoredAugmentedProjection input data)
  have hs : ((List.finRange data.size).map (fun i=>(readStoredAugmentedProjection input data i).cost)).sum≤7*data.size := by
    have aux : ∀ids : List (Fin data.size),
        (ids.map (fun i=>(readStoredAugmentedProjection input data i).cost)).sum≤7*ids.length := by
      intro ids
      induction ids with
      | nil=>rfl
      | cons i rest ih=>
        have hi:=readStoredAugmentedProjection_cost input data i
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    simpa only [List.length_finRange] using aux (List.finRange data.size)
  have hn:=data.size_le
  change (buildDependentTable (readStoredAugmentedProjection input data)).cost≤_
  omega
end SSSP.Outer
