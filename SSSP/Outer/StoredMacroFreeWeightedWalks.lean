import SSSP.Outer.StoredMacroFreeWeightedGraph
import SSSP.Outer.MacroFreeWeightedGraph

/-! The numeric macro-free graph has exactly the augmented macro-free walks.
All state identifications below are correctness-only; adjacency was already
built from the retained numeric arc fields by the implemented constructor. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data)

noncomputable abbrev storedMacroFreeWeightedGraph : WeightedDigraph :=
  (buildStoredMacroFreeWeightedGraph network).val

 theorem storedMacroFreeWeightedGraph_mem_augmented (x y : AugState D cert hmst) (weight : ℝ) :
    (data.index y,weight) ∈ (storedMacroFreeWeightedGraph network).adj (data.index x) ↔
      ∃kind,AugHasArc D cert hmst x y kind ∧ kind.isMacro=false ∧ weight=augArcLen D cert hmst kind := by
  rw [buildStoredMacroFreeWeightedGraph_mem]
  constructor
  · rintro ⟨e,hs,ht,hmacro,hw⟩
    let row := network.arcs[e.val]
    have ha := row.valid
    change AugHasArc D cert hmst (data.index.symm row.source) (data.index.symm row.target) row.kind at ha
    rw [hs,ht,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at ha
    exact ⟨row.kind,ha,hmacro,hw.symm.trans row.length_eq⟩
  · rintro ⟨kind,ha,hmacro,hw⟩
    obtain ⟨e,hs,ht,hkind⟩ := network.complete x y kind ha
    refine ⟨e,hs,ht,?_,?_⟩
    · rw [hkind];exact hmacro
    · exact network.arcs[e.val].length_eq.trans ((congrArg (augArcLen D cert hmst) hkind).trans hw.symm)

 theorem storedAugMacroFreeWalk_lift {x y : AugState D cert hmst}
    (walk : AugStateWalk D cert hmst x y) (free : walk.isMacroFree) :
    ∃q : (storedMacroFreeWeightedGraph network).Walk (data.index x) (data.index y),
      ∀a : WithTop ℝ,0≤a→carryBottleneck q a=max a (walk.maxArcLen : WithTop ℝ) := by
  induction walk with
  | nil x =>
    refine ⟨.nil _,?_⟩
    intro a ha
    simpa only [carryBottleneck,AugStateWalk.maxArcLen,WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons x mid y kind hk rest ih =>
    obtain ⟨q,hq⟩ := ih free.2
    refine ⟨.cons (augArcLen D cert hmst kind)
      ((storedMacroFreeWeightedGraph_mem_augmented network x mid _).mpr ⟨kind,hk,free.1,rfl⟩) q,?_⟩
    intro a ha
    simp only [carryBottleneck]
    rw [hq _ (ha.trans (le_max_left _ _))]
    simp only [AugStateWalk.maxArcLen,WithTop.coe_max,max_assoc]

 theorem storedMacroFreeWeightedWalk_project {i j : Fin data.size}
    (walk : (storedMacroFreeWeightedGraph network).Walk i j) :
    ∃q : AugStateWalk D cert hmst (data.index.symm i) (data.index.symm j),q.isMacroFree ∧
      ∀a : WithTop ℝ,0≤a→carryBottleneck walk a=max a (q.maxArcLen : WithTop ℝ) := by
  induction walk using @WeightedDigraph.Walk.rec (storedMacroFreeWeightedGraph network) with
  | nil i =>
    refine ⟨.nil _,trivial,?_⟩
    intro a ha
    simpa only [carryBottleneck,AugStateWalk.maxArcLen,WithTop.coe_zero] using (max_eq_left ha).symm
  | @cons i mid j weight hm rest ih =>
    have hm' : (data.index (data.index.symm mid),weight) ∈
        (storedMacroFreeWeightedGraph network).adj (data.index (data.index.symm i)) := by
      simpa only [Equiv.apply_symm_apply] using hm
    obtain ⟨kind,hkind,hfree,hw⟩ :=
      (storedMacroFreeWeightedGraph_mem_augmented network (data.index.symm i) (data.index.symm mid) weight).mp hm'
    obtain ⟨q,hq,hcarry⟩ := ih
    refine ⟨.cons kind hkind q,⟨hfree,hq⟩,?_⟩
    intro a ha
    simp only [carryBottleneck]
    rw [hcarry _ (ha.trans (le_max_left _ _)),hw]
    simp only [AugStateWalk.maxArcLen,WithTop.coe_max,max_assoc]

end SSSP.Outer
