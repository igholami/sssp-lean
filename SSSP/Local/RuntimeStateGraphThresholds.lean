import SSSP.Local.RuntimeStateGraphWalks
import SSSP.Local.LocalGeneralGraph
import SSSP.Local.LocalLaminar

/-! Threshold SCC transport for the actual state graph and retained arc arrays. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {P : RadialParams G} {input : PreparedRuntimeRadialGraph P}
  (output : ConstructedRuntimeStateGraph P input)

theorem ConstructedRuntimeStateGraph.realizes_bounded_walk
    {x y : StateVertex P} (walk : P.StateWalk x y) :
    ∃q : output.graph.Walk (output.stateIndex x) (output.stateIndex y),
      q.len=walk.len ∧ ∀leW : ℝ → Prop,(∀a,a≤walk.maxArcLen → leW a) →
        StateWalkAllArcs (fun e => leW (output.graph.len e)) q := by
  induction walk with
  | nil x => exact ⟨.nil _,rfl,fun _ _ => trivial⟩
  | @cons x y z kind harc rest ih =>
    obtain ⟨q,hq,hall⟩ := ih
    have hm := (input.arcs_complete x y kind).mpr harc
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hm
    let i : Fin input.arcs.length := ⟨j,hj⟩
    let e := output.arcRecord.symm i
    have hre : input.arcs[output.arcRecord e]=(x,y,kind) := by
      simpa only [e,Equiv.apply_symm_apply,i,Fin.getElem_fin] using he
    have hs : output.graph.src e=output.stateIndex x := by rw [output.src_eq,hre]
    have hd : output.graph.dst e=output.stateIndex y := by rw [output.dst_eq,hre]
    have hl : output.graph.len e=P.arcLen kind := by rw [output.length_eq,hre]
    refine ⟨.cons e hs hd q,?_,?_⟩
    · simp only [StateGraph.Walk.len,RadialParams.StateWalk.len,hl,hq]
    · intro leW hle
      refine ⟨?_,hall leW (fun a ha => hle a (ha.trans (le_max_right _ _)))⟩
      change leW (output.graph.len e)
      rw [hl]
      exact hle _ (le_max_left _ _)

theorem ConstructedRuntimeStateGraph.bounded_walk_to_radial
    {x y : Fin output.graph.N} (walk : output.graph.Walk x y)
    (leW : ℝ → Prop) (h0 : leW 0)
    (hall : StateWalkAllArcs (fun e => leW (output.graph.len e)) walk) :
    ∃q : P.StateWalk (output.stateIndex.symm x) (output.stateIndex.symm y),
      q.len=walk.len ∧ leW q.maxArcLen := by
  induction walk with
  | nil x => exact ⟨.nil _,rfl,h0⟩
  | @cons x y z e hsrc hdst rest ih =>
    obtain ⟨q,hq,hbound⟩ := ih hall.2
    let record := input.arcs[output.arcRecord e]
    have hm : record∈input.arcs := List.getElem_mem (output.arcRecord e).isLt
    have harc := (input.arcs_complete record.1 record.2.1 record.2.2).mp hm
    have hs : record.1=output.stateIndex.symm x := by
      apply output.stateIndex.injective
      exact ((output.src_eq e).symm.trans hsrc).trans (output.stateIndex.apply_symm_apply x).symm
    have hd : record.2.1=output.stateIndex.symm y := by
      apply output.stateIndex.injective
      exact ((output.dst_eq e).symm.trans hdst).trans (output.stateIndex.apply_symm_apply y).symm
    have ha : P.HasArc (output.stateIndex.symm x) (output.stateIndex.symm y) record.2.2 := by
      rwa [← hs,← hd]
    refine ⟨.cons record.2.2 ha q,?_,?_⟩
    · simp only [RadialParams.StateWalk.len,StateGraph.Walk.len,hq,output.length_eq]
      rfl
    · change leW (max (P.arcLen record.2.2) q.maxArcLen)
      rcases le_total (P.arcLen record.2.2) q.maxArcLen with h | h
      · rw [max_eq_right h]
        exact hbound
      · rw [max_eq_left h]
        have he := hall.1
        change leW (output.graph.len e) at he
        rw [output.length_eq] at he
        exact he

variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

theorem runtimeStateGraph_scc_iff
    {input : PreparedRuntimeRadialGraph (localRadialParams G T D)}
    (output : ConstructedRuntimeStateGraph (localRadialParams G T D) input)
    (leW : ℝ → Prop) (h0 : leW 0)
    (hdown : ∀{a b : ℝ},a≤b → leW b → leW a)
    (x y : StateVertex (localRadialParams G T D)) :
    StateDirSCC output.graph (fun e => leW (output.graph.len e))
      (output.stateIndex x) (output.stateIndex y) ↔ DirThresholdSCC G T D leW x y := by
  constructor
  · rintro ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩
    obtain ⟨p,_,hp⟩ := output.bounded_walk_to_radial forward leW h0 hf
    obtain ⟨q,_,hq⟩ := output.bounded_walk_to_radial backward leW h0 hb
    constructor
    · have hr : DirThresholdReach G T D leW
          (output.stateIndex.symm (output.stateIndex x)) (output.stateIndex.symm (output.stateIndex y)) := ⟨p,hp⟩
      simpa only [Equiv.symm_apply_apply] using hr
    · have hr : DirThresholdReach G T D leW
          (output.stateIndex.symm (output.stateIndex y)) (output.stateIndex.symm (output.stateIndex x)) := ⟨q,hq⟩
      simpa only [Equiv.symm_apply_apply] using hr
  · rintro ⟨⟨forward,hf⟩,⟨backward,hb⟩⟩
    obtain ⟨p,_,hp⟩ := output.realizes_bounded_walk forward
    obtain ⟨q,_,hq⟩ := output.realizes_bounded_walk backward
    exact ⟨⟨p,hp leW (fun _ h => hdown h hf)⟩,⟨q,hq leW (fun _ h => hdown h hb)⟩⟩

end SSSP.Local
