import SSSP.Outer.StoredAugmentedStateGraph
import SSSP.Outer.OuterStateGraph
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (output : StoredAugmentedStateGraph data)

private def castAugmentedWalk {x y x' y' : AugState D cert hmst}
    (hx : x=x') (hy : y=y') (walk : AugStateWalk D cert hmst x y) : AugStateWalk D cert hmst x' y' := by
  cases hx
  cases hy
  exact walk

private theorem castAugmentedWalk_max {x y x' y' : AugState D cert hmst}
    (hx : x=x') (hy : y=y') (walk : AugStateWalk D cert hmst x y) :
    (castAugmentedWalk hx hy walk).maxArcLen=walk.maxArcLen := by
  cases hx
  cases hy
  rfl

 theorem StoredAugmentedStateGraph.realizes_walk
    {x y : AugState D cert hmst} (walk : AugStateWalk D cert hmst x y) :
    ∃q : output.graph.Walk (data.index x) (data.index y),q.len=walk.len := by
  induction walk with
  | nil x=>exact ⟨.nil _,rfl⟩
  | @cons x y z kind ha rest ih=>
    obtain ⟨q,hq⟩:=ih
    obtain ⟨e,hs,hd,hk⟩:=output.network.complete x y kind ha
    have hl : output.graph.len e=augArcLen D cert hmst kind:=
      output.network.arcs[e.val].length_eq.trans (congrArg (augArcLen D cert hmst) hk)
    exact ⟨.cons e hs hd q,by simp only [StateGraph.Walk.len,AugStateWalk.len,hl,hq]⟩

 theorem StoredAugmentedStateGraph.realizes_bounded_walk
    {x y : AugState D cert hmst} (walk : AugStateWalk D cert hmst x y) :
    ∃q : output.graph.Walk (data.index x) (data.index y),q.len=walk.len ∧
      ∀leW : ℝ→Prop,(∀a,a≤walk.maxArcLen→leW a)→StateWalkAllArcs (fun e=>leW (output.graph.len e)) q := by
  induction walk with
  | nil x=>exact ⟨.nil _,rfl,fun _ _=>trivial⟩
  | @cons x y z kind ha rest ih=>
    obtain ⟨q,hq,hbound⟩:=ih
    obtain ⟨e,hs,hd,hk⟩:=output.network.complete x y kind ha
    have hl : output.graph.len e=augArcLen D cert hmst kind:=
      output.network.arcs[e.val].length_eq.trans (congrArg (augArcLen D cert hmst) hk)
    refine ⟨.cons e hs hd q,by simp only [StateGraph.Walk.len,AugStateWalk.len,hl,hq],?_⟩
    intro leW hle
    refine ⟨?_,hbound leW (fun a ha=>hle a (ha.trans (le_max_right _ _)))⟩
    exact Eq.mpr (congrArg leW hl) (hle _ (le_max_left _ _))

 theorem StoredAugmentedStateGraph.bounded_walk_to_augmented
    {x y : Fin output.graph.N} (walk : output.graph.Walk x y)
    (leW : ℝ→Prop) (h0 : leW 0)
    (hall : StateWalkAllArcs (fun e=>leW (output.graph.len e)) walk) :
    ∃q : AugStateWalk D cert hmst (data.index.symm x) (data.index.symm y),q.len=walk.len ∧ leW q.maxArcLen := by
  induction walk with
  | nil x=>exact ⟨.nil _,rfl,h0⟩
  | @cons x y z e hs hd rest ih=>
    obtain ⟨q,hq,hbound⟩:=ih hall.2
    let record:=output.network.arcs[e.val]
    have ha:=record.valid
    change AugHasArc D cert hmst (data.index.symm (output.graph.src e))
      (data.index.symm (output.graph.dst e)) record.kind at ha
    rw [hs,hd] at ha
    refine ⟨.cons record.kind ha q,?_,?_⟩
    · simp only [AugStateWalk.len,StateGraph.Walk.len,hq]
      exact congrArg (fun w=>w+rest.len) record.length_eq.symm
    · change leW (max (augArcLen D cert hmst record.kind) q.maxArcLen)
      rcases le_total (augArcLen D cert hmst record.kind) q.maxArcLen with h|h
      · rw [max_eq_right h]
        exact hbound
      · rw [max_eq_left h]
        exact record.length_eq ▸ hall.1

 theorem StoredAugmentedStateGraph.threshold_scc_iff (leW : ℝ→Prop) (h0 : leW 0)
    (hdown : ∀{a b : ℝ},a≤b→leW b→leW a) (x y : AugState D cert hmst) :
    StateDirSCC output.graph (fun e=>leW (output.graph.len e)) (data.index x) (data.index y) ↔
      OuterDirThresholdSCC D cert hmst leW x y := by
  constructor
  · rintro ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩
    obtain ⟨p,_,hp⟩:=output.bounded_walk_to_augmented forward leW h0 hf
    obtain ⟨q,_,hq⟩:=output.bounded_walk_to_augmented backward leW h0 hb
    let p':=castAugmentedWalk (data.index.symm_apply_apply x) (data.index.symm_apply_apply y) p
    let q':=castAugmentedWalk (data.index.symm_apply_apply y) (data.index.symm_apply_apply x) q
    have hp' : leW p'.maxArcLen:=Eq.mpr (congrArg leW (castAugmentedWalk_max _ _ p)) hp
    have hq' : leW q'.maxArcLen:=Eq.mpr (congrArg leW (castAugmentedWalk_max _ _ q)) hq
    exact ⟨⟨p',hp'⟩,⟨q',hq'⟩⟩
  · rintro ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩
    obtain ⟨p,_,hp⟩:=output.realizes_bounded_walk forward
    obtain ⟨q,_,hq⟩:=output.realizes_bounded_walk backward
    exact ⟨⟨p,hp leW (fun _ ha=>hdown ha hf)⟩,⟨q,hq leW (fun _ ha=>hdown ha hb)⟩⟩

 theorem StoredAugmentedStateGraph.geodesic_realized (s t : Fin G.n) (p : G.toMultigraph.Walk s t)
    (hgeo : ∀q : G.toMultigraph.Walk s t,p.len≤q.len) :
    ∃y : Fin output.graph.N,output.graph.proj y=t ∧
      ∃q : output.graph.Walk (data.index (.ord ((outerRadialParams D cert hmst).inNativeState s))) y,q.len=p.len := by
  obtain ⟨z,hz,q,hq⟩:=(outer_augmented_geodesic_lift D cert hmst).1 s t p hgeo
  obtain ⟨walk,hwalk⟩:=output.realizes_walk q
  refine ⟨data.index z,?_,walk,hwalk.trans hq⟩
  change output.physical (data.index z)=t
  rw [output.physical_eq,Equiv.symm_apply_apply]
  exact hz
end SSSP.Outer
