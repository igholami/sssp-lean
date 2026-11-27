import SSSP.Outer.OuterAtomEquivalence

/-! The outer atom equivalence is the closure of explicitly selectable block
MST edges below the corresponding stored cutoff. No attachment or corridor
edge is needed in the component computation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) (ctx : OuterGridCtx D cert hmst)

def OuterPartMSTStep (u v : Fin (outerStateGraph D cert hmst).N) : Prop :=
  ∃ (B : Fin (outerRadialParams D cert hmst).numBlocks)
    (x y : StateVertex (outerRadialParams D cert hmst)) (w : ℝ),
    2 ≤ blockSize (outerRadialParams D cert hmst) B ∧
    (outerStateEquiv D cert hmst).symm u = .ord x ∧
    (outerStateEquiv D cert hmst).symm v = .ord y ∧
    (outerRadialParams D cert hmst).blockOf x = B ∧
    IsBlockMSTEdge (outerRadialParams D cert hmst) x y w ∧ w < ctx.blkCutoff B

theorem outerPartMSTStep_same {u v : Fin (outerStateGraph D cert hmst).N}
    (h : OuterPartMSTStep D cert hmst ctx u v) : SameOuterPart D cert hmst ctx u v := by
  obtain ⟨B,x,y,w,hns,hx,hy,hxB,hedge,hw⟩ := h
  have hyB : (outerRadialParams D cert hmst).blockOf y = B := by
    obtain ⟨i,ha,_⟩ := hasArc_of_isBlockMSTEdge _ hedge
    exact ((outerRadialParams D cert hmst).blockOf_eq_iff x y).mpr
      (Relation.ReflTransGen.single ⟨i,ha⟩) |>.symm.trans hxB
  exact Or.inr ⟨B,x,y,hns,hx,hy,hxB,hyB,
    Relation.ReflTransGen.single ⟨w,hedge,hw⟩⟩

theorem sameOuterPart_iff_mstClosure (u v : Fin (outerStateGraph D cert hmst).N) :
    SameOuterPart D cert hmst ctx u v ↔
      Relation.ReflTransGen (OuterPartMSTStep D cert hmst ctx) u v := by
  constructor
  · rintro (rfl | ⟨B,x,y,hns,hx,hy,hxB,hyB,hconn⟩)
    · exact .refl
    · let P := outerRadialParams D cert hmst
      let ix := outerStateEquiv D cert hmst
      have hgen : ∀z : OuterJoinVertex D cert hmst,
          Relation.ReflTransGen (OuterJoinEdge D cert hmst (· < ctx.blkCutoff B))
            (.inl (.ord x)) z →
          ∃oy : StateVertex P,z = .inl (.ord oy) ∧ P.blockOf oy = B ∧
            Relation.ReflTransGen (OuterPartMSTStep D cert hmst ctx) u (ix (.ord oy)) := by
        intro z hz
        induction hz with
        | refl =>
            refine ⟨x,rfl,hxB,?_⟩
            have he : ix (.ord x) = u := by rw [←hx]; exact ix.apply_symm_apply u
            rw [he]
        | @tail a c _ hstep ih =>
            obtain ⟨oa,rfl,haB,hreach⟩ := ih
            cases c with
            | inl state =>
                cases state with
                | ord oc =>
                    obtain ⟨w,hedge,hw⟩ := hstep
                    have hcB : P.blockOf oc = B := by
                      obtain ⟨i,hi,_⟩ := hasArc_of_isBlockMSTEdge P hedge
                      exact ((P.blockOf_eq_iff oa oc).mpr
                        (Relation.ReflTransGen.single ⟨i,hi⟩)).symm.trans haB
                    exact ⟨oc,rfl,hcB,Relation.ReflTransGen.tail hreach
                      ⟨B,oa,oc,w,hns,ix.symm_apply_apply _,ix.symm_apply_apply _,haB,hedge,hw⟩⟩
                | treeIn q => simp only [OuterJoinEdge] at hstep
                | treeOut q => simp only [OuterJoinEdge] at hstep
            | inr p =>
                obtain ⟨_,th,hth,hlt⟩ := hstep
                exact False.elim (outer_no_join_below_cutoff D cert hmst
                  (ctx.blkCutoff_le_scale B) haB hth hlt)
      obtain ⟨oy,he,_,hr⟩ := hgen (.inl (.ord y)) hconn
      have hoy : y = oy := by cases he; rfl
      subst oy
      have hv : ix (.ord y) = v := by rw [←hy]; exact ix.apply_symm_apply v
      rwa [hv] at hr
  · intro h
    induction h with
    | refl => exact sameOuterPart_refl D cert hmst ctx _
    | tail _ hs ih =>
        exact sameOuterPart_trans D cert hmst ctx ih (outerPartMSTStep_same D cert hmst ctx hs)

end SSSP.Outer
