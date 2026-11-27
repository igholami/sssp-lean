import SSSP.Outer.PreparedOuterPartition
import SSSP.Outer.ScalesAndSubstitution

/-! Outer composition retaining computed numeric part tables, packed atom
vertices and implementation-produced ranks, then consuming the returned local
atom results. The global cluster family and its parent/height construction
remain the semantic laminar builder; no paper-optimal cost is asserted here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical

noncomputable def buildOuterHierarchyPreparedLocal {G : PosGraph}
    {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n → ℝ) (hc : ∀v,coordinate v = J D cert v) :
    Comp (OuterHierarchyResult G) :=
  Comp.bind (buildOuterStateGraphAndThreshold D cert hmst tables tree coordinate hc) fun data =>
  Comp.bind (buildOuterGridPreparation D cert hmst data.th data.th_eq) fun grid =>
    let ctx := mkOuterGridCtxOf D cert hmst grid.inputs
    let partition := buildPreparedOuterPartition D cert hmst ctx
    partition.bindWith fun PH hPH =>
      Comp.bind (substituteAtomsStored PH) fun sub =>
        Comp.pure {
          D_out := sub.D'
          N_le := by
            have h₁ := sub.N_le
            have h₂ := outerStateGraph_N_le D cert hmst
            omega
          M_le := by
            have h₁ := sub.M_le
            have h₂ := outerStateGraph_M_le D cert hmst
            have h₃ := outerStateGraph_N_le D cert hmst
            omega
          H_out := sub.H'
          c0_eq := sub.c0_eq.trans (by rw [hPH];exact buildPreparedOuterPartition_c0 D cert hmst ctx)
          isAnc_root := sub.isAnc_root
          nativeEntry := fun v => sub.nativeCopy (outerNativeIn D cert hmst v)
          nativeEntry_proj := fun v => by rw [sub.proj_eq,sub.oldState_nativeCopy,outerNativeIn_proj]
          geodesic_realized := fun s t p hgeo => by
            obtain ⟨u,hu,w,hw⟩ := outerStateGraph_geodesic_lift D cert hmst s t p hgeo
            have hd0 : ((0 : ℝ) : WithTop ℝ) = targetDist G.toMultigraph [(s,0)]
                ((outerStateGraph D cert hmst).proj (outerNativeIn D cert hmst s)) := by
              rw [outerNativeIn_proj,targetDist_single,G.toMultigraph.dist_self]
            have htight : ((0+w.len : ℝ) : WithTop ℝ) = targetDist G.toMultigraph [(s,0)]
                ((outerStateGraph D cert hmst).proj u) := by
              rw [zero_add,hw,hu,targetDist_single]
              obtain ⟨d,hd,_,⟨q,hq⟩,hmin⟩ := G.toMultigraph.dist_eq_coe_of_reachable (G.connected s t)
              rw [hd]
              congr 1
              exact le_antisymm ((hgeo q).trans (le_of_eq hq)) (hmin p)
            obtain ⟨y,hy,w',hw'⟩ := sub.splice_tight_walk [(s,0)] w hd0 htight
            exact ⟨y,by rw [sub.proj_eq,hy,hu],w',hw'.trans hw⟩
          no_underestimates := sub.no_underestimates }

end SSSP.Outer
