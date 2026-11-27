import SSSP.Outer.StoredPrunedEdgeRecords
import SSSP.Outer.OuterGeodesicLift
import SSSP.Local.StateDensePacking
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

 def scanNonpivots (pivot : Fin G.n→Bool) : List (Fin G.n)→Comp (List (Fin G.n))
  | []=>Comp.pure []
  | v::rest=>Comp.bind (Comp.emit .arrayRead (pivot v)) fun ispivot=>
      Comp.bind (Comp.emit .branch ispivot) fun ispivot=>
      Comp.bind (scanNonpivots pivot rest) fun tail=>
        if ispivot then Comp.pure tail else Comp.emit .arrayWrite (v::tail)

@[simp] theorem scanNonpivots_val (pivot : Fin G.n→Bool) (vertices : List (Fin G.n)) :
    (scanNonpivots pivot vertices).val=vertices.filter (fun v=>!pivot v) := by
  induction vertices with
  | nil=>rfl
  | cons v rest ih=>simp only [scanNonpivots,Comp.bind_val',Comp.emit_val];cases h:pivot v <;> simp [h,ih,List.filter_cons]

theorem scanNonpivots_cost (pivot : Fin G.n→Bool) (vertices : List (Fin G.n)) :
    (scanNonpivots pivot vertices).cost≤3*vertices.length := by
  induction vertices with
  | nil=>rfl
  | cons v rest ih=>
    simp only [scanNonpivots,Comp.bind_cost',Comp.emit_val,Comp.emit_cost]
    cases pivot v <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.pure_cost,Comp.emit_cost,List.length_cons] <;> omega

 def nonpivotSubtypeEquiv (vertices : List (Fin G.n)) (hvertices : ∀v,v∈vertices ↔ v∉D.A) :
    {v : Fin G.n //v∉D.A} ≃ {v : Fin G.n //v∈vertices} where
  toFun:=fun v=>⟨v.val,(hvertices v.val).mpr v.property⟩
  invFun:=fun v=>⟨v.val,(hvertices v.val).mp v.property⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

/-- Ordinary IDs and both special owner-tree copies use retained forward and
inverse arrays. Special copies share one nonpivot lookup table. -/
structure StoredAugmentedStatePacking
    (ordinary : DenseStatePacking (outerRadialParams D cert hmst)) where
  nonpivots : List (Fin G.n)
  nonpivots_nodup : nonpivots.Nodup
  nonpivots_complete : ∀v,v∈nonpivots ↔ v∉D.A
  special : PackedVertexData nonpivots
  index : AugState D cert hmst ≃ Fin (ordinary.arrays.inverse.size+(special.inverse.size+special.inverse.size))
  index_eq : index=(augStateEquiv D cert hmst).trans
    ((Equiv.sumCongr ordinary.index (Equiv.sumCongr
      ((nonpivotSubtypeEquiv D nonpivots nonpivots_complete).trans (special.equivSubtype nonpivots_nodup))
      ((nonpivotSubtypeEquiv D nonpivots nonpivots_complete).trans (special.equivSubtype nonpivots_nodup)))).trans
        ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv))

noncomputable def buildStoredAugmentedStatePacking (data : AuxEdgeTables D cert)
    (ordinary : DenseStatePacking (outerRadialParams D cert hmst)) :
    Comp (StoredAugmentedStatePacking D cert hmst ordinary) := by
  let nonpivots:=scanNonpivots data.pivots (List.finRange G.n)
  have he : nonpivots.val=(List.finRange G.n).filter (fun v=>!data.pivots v):=scanNonpivots_val _ _
  have hn : nonpivots.val.Nodup:=by rw [he];exact (List.nodup_finRange _).filter _
  have hc : ∀v,v∈nonpivots.val ↔ v∉D.A := by
    intro v
    rw [he,List.mem_filter]
    simp only [List.mem_finRange,true_and,Bool.not_eq_true_eq_eq_false]
    exact (Bool.eq_false_iff).trans (not_congr (data.pivots_correct v))
  let special:=packVertices nonpivots.val hn
  let eqv:=(nonpivotSubtypeEquiv D nonpivots.val hc).trans (special.val.equivSubtype hn)
  exact {
    val := {
      nonpivots:=nonpivots.val
      nonpivots_nodup:=hn
      nonpivots_complete:=hc
      special:=special.val
      index:=(augStateEquiv D cert hmst).trans
        ((Equiv.sumCongr ordinary.index (Equiv.sumCongr eqv eqv)).trans
          ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)),index_eq:=rfl}
    trace:=nonpivots.trace++special.trace }

theorem buildStoredAugmentedStatePacking_cost (data : AuxEdgeTables D cert)
    (ordinary : DenseStatePacking (outerRadialParams D cert hmst)) :
    (buildStoredAugmentedStatePacking D cert hmst data ordinary).cost≤9*G.n := by
  have hs:=scanNonpivots_cost data.pivots (List.finRange G.n)
  have hl : (scanNonpivots data.pivots (List.finRange G.n)).val.length≤G.n := by
    rw [scanNonpivots_val]
    exact (List.length_filter_le _ _).trans (by simp)
  unfold buildStoredAugmentedStatePacking
  simp only [Comp.cost,List.length_append]
  change (scanNonpivots data.pivots (List.finRange G.n)).cost+(packVertices _ _).cost≤_
  rw [packVertices_cost]
  simp only [List.length_finRange] at hs
  omega
end SSSP.Outer
