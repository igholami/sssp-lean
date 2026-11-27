import SSSP.Local.RuntimeStateArcConstruction
import SSSP.Primitives.BucketConstruction
import SSSP.Evaluation.Hierarchy

/-! Package the returned physical projection, arc arrays and directed incidence
lists as a state graph. Semantic relations occur only in the certificates. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure ConstructedRuntimeStateGraph (input : PreparedRuntimeRadialGraph P) where
  graph : StateGraph G.toMultigraph
  n_eq : graph.N=input.packing.arrays.inverse.size
  m_eq : graph.M=input.arcs.length
  stateIndex : StateVertex P ≃ Fin graph.N
  proj_eq : ∀z,graph.proj (stateIndex z)=P.statePhys z
  arcRecord : Fin graph.M ≃ Fin input.arcs.length
  src_eq : ∀e,graph.src e=stateIndex input.arcs[arcRecord e].1
  dst_eq : ∀e,graph.dst e=stateIndex input.arcs[arcRecord e].2.1
  length_eq : ∀e,graph.len e=P.arcLen input.arcs[arcRecord e].2.2

noncomputable def buildRuntimeStateGraph (input : PreparedRuntimeRadialGraph P) :
    Comp (ConstructedRuntimeStateGraph P input) := by
  let table := buildRuntimeStateArcTable P input
  let adjacency := buildBuckets (fun i : Fin input.arcs.length => (table.val i).src) id
    (List.finRange input.arcs.length)
  let graph : StateGraph G.toMultigraph :=
    { N := input.packing.arrays.inverse.size
      M := input.arcs.length
      src := fun i => (table.val i).src
      dst := fun i => (table.val i).dst
      len := fun i => (table.val i).length
      len_nonneg := fun i => ((table.val i).length_eq).symm ▸ P.arcLen_nonneg _
      proj := input.physical
      arc_feasible := by
        intro i
        rw [(table.val i).src_eq,(table.val i).dst_eq,input.physical_eq,input.physical_eq,
          input.packing.index.symm_apply_apply,input.packing.index.symm_apply_apply,(table.val i).length_eq]
        have ha := (input.arcs_complete _ _ _).mp (List.getElem_mem i.isLt)
        let walk : P.StateWalk input.arcs[i].1 input.arcs[i].2.1 :=
          .cons input.arcs[i].2.2 ha (.nil _)
        have hd := G.toMultigraph.dist_le_walk walk.project
        rw [walk.project_len] at hd
        simpa only [walk,RadialParams.StateWalk.len,add_zero] using hd
      outAdj := adjacency.val
      outAdj_mem := by
        intro x e
        rw [buildBuckets_val]
        simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,id_eq]
        constructor
        · rintro ⟨i,hi,rfl⟩
          exact of_decide_eq_true hi
        · intro he
          exact ⟨e,decide_eq_true he,rfl⟩
      outAdj_nodup := by
        intro x
        rw [buildBuckets_val]
        simpa only [List.map_id] using (List.nodup_finRange input.arcs.length).filter
          (fun i => decide ((table.val i).src=x))
      outAdj_sum_len := by
        change (∑x : Fin input.packing.arrays.inverse.size,
          ((buildBuckets (fun i : Fin input.arcs.length => (table.val i).src) id
            (List.finRange input.arcs.length)).val x).length)=input.arcs.length
        simp_rw [buildBuckets_val]
        exact (bucket_sum_length (fun i : Fin input.arcs.length => (table.val i).src) id
          (List.finRange input.arcs.length)).trans (List.length_finRange (n:=input.arcs.length)) }
  exact
    { val :=
        { graph := graph
          n_eq := rfl
          m_eq := rfl
          stateIndex := input.packing.index
          proj_eq := by
            intro z
            exact (input.physical_eq _).trans (congrArg P.statePhys (input.packing.index.symm_apply_apply z))
          arcRecord := Equiv.refl _
          src_eq := fun i => (table.val i).src_eq
          dst_eq := fun i => (table.val i).dst_eq
          length_eq := fun i => (table.val i).length_eq }
      trace := table.trace++adjacency.trace }

theorem buildRuntimeStateGraph_cost (input : PreparedRuntimeRadialGraph P) :
    (buildRuntimeStateGraph P input).cost ≤ input.packing.arrays.inverse.size+19*input.arcs.length := by
  let table := buildRuntimeStateArcTable P input
  have ht := buildRuntimeStateArcTable_cost P input
  have ha := buildBuckets_cost (fun i : Fin input.arcs.length => (table.val i).src) id
    (List.finRange input.arcs.length)
  rw [List.length_finRange] at ha
  unfold buildRuntimeStateGraph
  simp only [Comp.cost,List.length_append]
  change table.cost+(buildBuckets (fun i : Fin input.arcs.length => (table.val i).src) id
    (List.finRange input.arcs.length)).cost≤_
  change table.cost≤15*input.arcs.length at ht
  omega

end SSSP.Local
