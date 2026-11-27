import SSSP.Auxiliary.RadiusRuntime
import SSSP.Primitives.BucketConstruction
import SSSP.Primitives.PackedVertices
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure AtomComponentRuntime where
 radii : GraphPieceRuntime D cert
 classification : RadiusRuntime radii
 values : RadiusValueCache (D := D) (cert := cert)
 components : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert)

noncomputable def buildAtomComponentRuntime (lower upper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v) :
 Comp (AtomComponentRuntime (D := D) (cert := cert)) :=
 Comp.bind (buildGraphPieceRuntime D cert lower upper hl hu) fun radii =>
 Comp.bind (buildRadiusRuntime radii) fun classification =>
 Comp.bind (buildRadiusValueCache radii classification) fun values =>
 Comp.bind (buildScaledAtomComponents D cert (fun v => (values.lookup v).width)
   (fun v hv => (values.lookup v).width_spec hv)) fun components =>
 Comp.pure ⟨radii,classification,values,components⟩

theorem buildAtomComponentRuntime_cost (lower upper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v) :
 ((buildAtomComponentRuntime lower upper hl hu).cost : ℝ) ≤
 551 * (((auxGraph D cert).m : ℝ) + (auxGraph D cert).n * tau (auxGraph D cert).n) +
 (53 + (radiusFingerCharge (Nat.clog 2 (16*D.h+2)) : ℝ)) * (auxGraph D cert).n +
 8 * Nat.clog 2 (16*D.h+2) + 10 := by
 let radii := (buildGraphPieceRuntime D cert lower upper hl hu).val
 let classification := (buildRadiusRuntime radii).val
 let values := (buildRadiusValueCache radii classification).val
 have hg := buildGraphPieceRuntime_cost D cert lower upper hl hu
 have hr : ((buildRadiusRuntime radii).cost : ℝ) ≤
     ((45 + radiusFingerCharge (Nat.clog 2 (16*D.h+2))) * (auxGraph D cert).n +
     27 * radii.components.edges.length + 8 * Nat.clog 2 (16*D.h+2) + 10 : ℕ) := by
   exact_mod_cast buildRadiusRuntime_cost radii
 have hv : ((buildRadiusValueCache radii classification).cost : ℝ) ≤ 8*(auxGraph D cert).n := by
   exact_mod_cast buildRadiusValueCache_cost radii classification
 have ha := buildScaledAtomComponents_cost D cert (fun v => (values.lookup v).width)
   (fun v hv => (values.lookup v).width_spec hv)
 have hlens : radii.components.edges.length ≤ (auxGraph D cert).m := by
   simpa only [Fintype.card_fin] using radii.components.edges_nodup.length_le_card
 have hlen : (radii.components.edges.length : ℝ) ≤ (auxGraph D cert).m := by exact_mod_cast hlens
 have htau : 0 ≤ (auxGraph D cert).n * tau (auxGraph D cert).n :=
   mul_nonneg (Nat.cast_nonneg _) (tau_pos _).le
 unfold buildAtomComponentRuntime
 simp only [Comp.bind_cost',Comp.pure_cost,Nat.cast_add,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat] at hr ⊢
 change ((buildGraphPieceRuntime D cert lower upper hl hu).cost : ℝ) +
   (((buildRadiusRuntime radii).cost : ℝ) + (((buildRadiusValueCache radii classification).cost : ℝ) +
   (((buildScaledAtomComponents D cert (fun v => (values.lookup v).width)
    (fun v hv => (values.lookup v).width_spec hv)).cost : ℝ) + 0))) ≤ _
 linarith

variable (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))

structure AtomVertexBuckets where
 vertices : Fin (auxGraph D cert).n → List (Fin (auxGraph D cert).n)
 exact : ∀c,C.components.representative c=c → vertices c=atomVertList D cert c

noncomputable def buildAtomVertexBuckets : Comp (AtomVertexBuckets C) :=
 let run := buildBuckets C.components.representative id (List.finRange (auxGraph D cert).n)
 {val := ⟨run.val,by
   intro c hc
   rw [buildBuckets_val,List.map_id]
   unfold atomVertList
   apply List.filter_congr
   intro v hv
   apply decide_eq_decide.mpr
   constructor
   · intro h
     have hh := (C.components.same_iff c v).mp (hc.trans h.symm)
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← C.edges_spec]; exact hh⟩
   · intro h
     have hh := (C.components.same_iff c v).mpr (by rw [C.edges_spec]; exact (Finset.mem_filter.mp h).2)
     exact hh.symm.trans hc⟩,
  trace := run.trace}

theorem buildAtomVertexBuckets_cost : (buildAtomVertexBuckets C).cost = 5*(auxGraph D cert).n := by
 change (buildBuckets C.components.representative id (List.finRange (auxGraph D cert).n)).cost = _
 rw [buildBuckets_cost,List.length_finRange]
 omega

end SSSP.Auxiliary
