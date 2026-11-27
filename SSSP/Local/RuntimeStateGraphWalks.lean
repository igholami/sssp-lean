import SSSP.Local.RuntimeStateGraphConstruction

/-! Every semantic radial walk is realized in the actual returned arc arrays.
The selected arc indices below are proof witnesses, not algorithmic outputs. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} {P : RadialParams G} {input : PreparedRuntimeRadialGraph P}
  (output : ConstructedRuntimeStateGraph P input)

theorem ConstructedRuntimeStateGraph.realizes_walk {x y : StateVertex P} (walk : P.StateWalk x y) :
    ∃q : output.graph.Walk (output.stateIndex x) (output.stateIndex y),q.len=walk.len := by
  induction walk with
  | nil x => exact ⟨.nil _,rfl⟩
  | @cons x y z kind harc rest ih =>
    obtain ⟨q,hq⟩ := ih
    have hm := (input.arcs_complete x y kind).mpr harc
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hm
    let i : Fin input.arcs.length := ⟨j,hj⟩
    let e := output.arcRecord.symm i
    have hre : input.arcs[output.arcRecord e]=(x,y,kind) := by
      simpa only [e,Equiv.apply_symm_apply,i,Fin.getElem_fin] using he
    have hsrc : output.graph.src e=output.stateIndex x := by rw [output.src_eq,hre]
    have hdst : output.graph.dst e=output.stateIndex y := by rw [output.dst_eq,hre]
    have hlen : output.graph.len e=P.arcLen kind := by rw [output.length_eq,hre]
    refine ⟨.cons e hsrc hdst q,?_⟩
    simp only [StateGraph.Walk.len,RadialParams.StateWalk.len,hlen,hq]

theorem ConstructedRuntimeStateGraph.walk_to_radial
    {x y : Fin output.graph.N} (walk : output.graph.Walk x y) :
    ∃q : P.StateWalk (output.stateIndex.symm x) (output.stateIndex.symm y),q.len=walk.len := by
  induction walk with
  | nil x => exact ⟨.nil _,rfl⟩
  | @cons x y z e hsrc hdst rest ih =>
    obtain ⟨q,hq⟩ := ih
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
    refine ⟨.cons record.2.2 ha q,?_⟩
    simp only [RadialParams.StateWalk.len,StateGraph.Walk.len,hq,output.length_eq]
    rfl

end SSSP.Local
