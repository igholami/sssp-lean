import SSSP.Outer.StoredNumericGridTables

/-! Erased block correspondence for the actual count and radius-minimum arrays.
The algorithms keep their returned numeric block identifiers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
namespace StoredNumericGridTables
variable (out : StoredNumericGridTables prep stars)

 theorem ordinaryBlock_same_iff (x y : StateVertex (outerRadialParams D cert hmst)) :
    out.ordinaryBlock (prep.ordinary.packing.index x)=out.ordinaryBlock (prep.ordinary.packing.index y) ↔
      (outerRadialParams D cert hmst).blockOf x=(outerRadialParams D cert hmst).blockOf y := by
  rw [out.ordinaryBlock_state_eq,out.ordinaryBlock_state_eq,stars.blocks.same_iff,
    augInSameBlock_ord_ord_iff]
  exact ((outerRadialParams D cert hmst).blockOf_eq_iff x y).symm

 theorem counts_eq_block (x : StateVertex (outerRadialParams D cert hmst)) :
    out.counts (out.ordinaryBlock (prep.ordinary.packing.index x)).castSucc=
      blockSize (outerRadialParams D cert hmst) ((outerRadialParams D cert hmst).blockOf x) := by
  rw [out.counts_eq,countIndexedStates_val,zero_add]
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  unfold blockSize blockStates
  apply Finset.card_bij (fun i _ => prep.ordinary.packing.index.symm i)
  · intro i hi
    simp only [List.toFinset_filter,List.toFinset_finRange,Finset.mem_filter,Finset.mem_univ,
      true_and,decide_eq_true_eq,Fin.castSucc_inj] at hi
    have hh := (out.ordinaryBlock_same_iff (prep.ordinary.packing.index.symm i) x).mp
      (by simpa only [Equiv.apply_symm_apply] using hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
  · intro i hi j hj he
    exact prep.ordinary.packing.index.symm.injective he
  · intro z hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz
    refine ⟨prep.ordinary.packing.index z,?_,prep.ordinary.packing.index.symm_apply_apply z⟩
    simp only [List.toFinset_filter,List.toFinset_finRange,Finset.mem_filter,Finset.mem_univ,
      true_and,decide_eq_true_eq,Fin.castSucc_inj]
    exact (out.ordinaryBlock_same_iff z x).mpr hz

 theorem scale_eq_block (x : StateVertex (outerRadialParams D cert hmst)) :
    outerScaleOf out.scale (out.ordinaryBlock (prep.ordinary.packing.index x))=
      outerBlockScale D cert hmst ((outerRadialParams D cert hmst).blockOf x) := by
  unfold outerScaleOf
  cases hs : out.scale (out.ordinaryBlock (prep.ordinary.packing.index x)).castSucc with
  | none =>
      exfalso
      have hspec := (buildStateArgminTable_spec (fun i =>(out.ordinaryBlock i).castSucc) out.radius
        (out.ordinaryBlock (prep.ordinary.packing.index x)).castSucc ⊤).mp
          (by rw [←out.scale_eq,hs];exact le_refl _)
      have hh := hspec (prep.ordinary.packing.index x) rfl
      rw [out.radius_state_eq] at hh
      simp only [top_le_iff,WithTop.coe_ne_top] at hh
  | some record =>
      rcases record with ⟨s,i⟩
      have hmin := buildStateArgminTable_minimizer (fun j =>(out.ordinaryBlock j).castSucc) out.radius
        (out.ordinaryBlock (prep.ordinary.packing.index x)).castSucc s i (out.scale_eq ▸ hs)
      let z := prep.ordinary.packing.index.symm i
      have hindex : prep.ordinary.packing.index z=i := prep.ordinary.packing.index.apply_symm_apply i
      have hgroup : out.ordinaryBlock (prep.ordinary.packing.index z)=out.ordinaryBlock (prep.ordinary.packing.index x) := by
        rw [hindex]
        exact Fin.castSucc_inj.mp hmin.1
      have hzB := (out.ordinaryBlock_same_iff z x).mp hgroup
      have hr : D.r ((outerRadialParams D cert hmst).statePhys z)=s := by
        apply WithTop.coe_injective
        exact (StoredNumericGridTables.radius_state_eq (prep:=prep) (stars:=stars) (out:=out) z).symm.trans (by rw [hindex];exact hmin.2.1)
      apply le_antisymm
      · obtain ⟨z0,hz0,hr0⟩ := outerBlockScale_attained D cert hmst ((outerRadialParams D cert hmst).blockOf x)
        have hgroup0 := (out.ordinaryBlock_same_iff z0 x).mpr hz0
        have hh := hmin.2.2 (prep.ordinary.packing.index z0) (congrArg Fin.castSucc hgroup0)
        rw [hmin.2.1,out.radius_state_eq] at hh
        have hs0 : s≤D.r ((outerRadialParams D cert hmst).statePhys z0) := WithTop.coe_le_coe.mp hh
        exact hs0.trans_eq hr0
      · rw [←hr]
        exact outerBlockScale_le D cert hmst hzB

end StoredNumericGridTables
end SSSP.Outer
