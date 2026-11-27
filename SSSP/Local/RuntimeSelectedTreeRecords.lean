import SSSP.Local.RuntimeSelectedTreeBlockConstruction
import SSSP.Local.RuntimeMSTThresholdConnectivity
import SSSP.Local.LocalTreeJoinRecords

/-! Read actual selected runtime MST edge IDs into state endpoint/weight records.
The retained selection arrays are consumed directly, without enumerating a finset. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)
  (partition : RuntimeBlockPartition P index) (arcs : List (RadialArcRecord P))

 def runtimeSelectedStateRecord {B : Fin partition.size}
    (selected : RuntimeSelectedTreeBlock P index partition arcs B) (e : Fin selected.block.graph.m) : StateTreeRecord P :=
  (index.symm (selected.block.embed (selected.block.graph.u e)),
    index.symm (selected.block.embed (selected.block.graph.v e)),selected.block.graph.w e)

noncomputable def readRuntimeSelectedTreeRecords {B : Fin partition.size}
    (selected : RuntimeSelectedTreeBlock P index partition arcs B) :
    List (Fin selected.block.graph.m) → Comp (List (StateTreeRecord P))
  | [] => Comp.pure []
  | e::rest => Comp.bind (Comp.emit .arrayRead (selected.block.graph.u e)) fun u =>
      Comp.bind (Comp.emit .arrayRead (selected.block.graph.v e)) fun v =>
      Comp.bind (Comp.emit .arrayRead (selected.block.embed u)) fun source =>
      Comp.bind (Comp.emit .arrayRead (selected.block.embed v)) fun target =>
      Comp.bind (Comp.emit .arrayRead (index.symm source)) fun x =>
      Comp.bind (Comp.emit .arrayRead (index.symm target)) fun y =>
      Comp.bind (Comp.emit .arrayRead (selected.block.graph.w e)) fun weight =>
      Comp.bind (readRuntimeSelectedTreeRecords selected rest) fun tail =>
        Comp.emit .arrayWrite ((x,y,weight)::tail)

@[simp] theorem readRuntimeSelectedTreeRecords_val {B : Fin partition.size}
    (selected : RuntimeSelectedTreeBlock P index partition arcs B) (edges : List (Fin selected.block.graph.m)) :
    (readRuntimeSelectedTreeRecords P index partition arcs selected edges).val=
      edges.map (runtimeSelectedStateRecord P index partition arcs selected) := by
  induction edges with
  | nil => rfl
  | cons e edges ih => simp [readRuntimeSelectedTreeRecords,Comp.bind_val',Comp.emit_val,ih,runtimeSelectedStateRecord]

@[simp] theorem readRuntimeSelectedTreeRecords_cost {B : Fin partition.size}
    (selected : RuntimeSelectedTreeBlock P index partition arcs B) (edges : List (Fin selected.block.graph.m)) :
    (readRuntimeSelectedTreeRecords P index partition arcs selected edges).cost=8*edges.length := by
  induction edges with
  | nil => rfl
  | cons e edges ih => simp [readRuntimeSelectedTreeRecords,Comp.bind_cost',Comp.emit_cost,ih]; omega

noncomputable def buildRuntimeSelectedTreeRecords
    (table : ∀B,RuntimeSelectedTreeBlock P index partition arcs B) :
    List (Fin partition.size) → Comp (List (StateTreeRecord P))
  | [] => Comp.pure []
  | B::rest => Comp.bind (Comp.emit .arrayRead (table B)) fun selected =>
      Comp.bind (readRuntimeSelectedTreeRecords P index partition arcs selected selected.selected) fun front =>
      Comp.bind (buildRuntimeSelectedTreeRecords table rest) fun tail => appendStateTreeRecords P front tail

 theorem buildRuntimeSelectedTreeRecords_val
    (table : ∀B,RuntimeSelectedTreeBlock P index partition arcs B) (blocks : List (Fin partition.size)) :
    (buildRuntimeSelectedTreeRecords P index partition arcs table blocks).val=
      blocks.flatMap (fun B=>(table B).selected.map (runtimeSelectedStateRecord P index partition arcs (table B))) := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [buildRuntimeSelectedTreeRecords,Comp.bind_val',Comp.emit_val,appendStateTreeRecords_val,
      readRuntimeSelectedTreeRecords_val,ih,List.flatMap_cons]

 theorem buildRuntimeSelectedTreeRecords_cost
    (table : ∀B,RuntimeSelectedTreeBlock P index partition arcs B) (blocks : List (Fin partition.size)) :
    (buildRuntimeSelectedTreeRecords P index partition arcs table blocks).cost=
      blocks.length+9*(blocks.map (fun B=>(table B).selected.length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [buildRuntimeSelectedTreeRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      readRuntimeSelectedTreeRecords_cost,appendStateTreeRecords_cost,readRuntimeSelectedTreeRecords_val,
      List.length_map,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

 def treeRecordThresholdStep (records : List (StateTreeRecord P)) (W : ℝ) (x y : StateVertex P) : Prop :=
  ∃w,((x,y,w)∈records ∨ (y,x,w)∈records) ∧ w≤W

 theorem runtimeSelectedRecords_threshold
    (table : ∀B,RuntimeSelectedTreeBlock P index partition arcs B)
    (blocks : List (Fin partition.size)) (hb : ∀B,B∈blocks) (W : ℝ) (x y : StateVertex P) :
    treeRecordThresholdStep P (buildRuntimeSelectedTreeRecords P index partition arcs table blocks).val W x y ↔
      runtimeTreeThresholdStep P index partition arcs (fun B=>(table B).block) W x y := by
  simp only [treeRecordThresholdStep,buildRuntimeSelectedTreeRecords_val,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨w,(⟨B,_,e,he,hfields⟩|⟨B,_,e,he,hfields⟩),hw⟩
    · have hm : e∈(table B).block.tree.edges := by rw [← (table B).selected_spec]; exact List.mem_toFinset.mpr he
      change (index.symm _,index.symm _,_)=(x,y,w) at hfields
      obtain ⟨hx,hrest⟩ := Prod.mk.inj hfields
      obtain ⟨hy,heq⟩ := Prod.mk.inj hrest
      have hx' := (index.apply_symm_apply _).symm.trans (congrArg index hx)
      have hy' := (index.apply_symm_apply _).symm.trans (congrArg index hy)
      exact ⟨B,_,_,e,hm,Or.inl ⟨rfl,rfl⟩,hx',hy',heq.le.trans hw⟩
    · have hm : e∈(table B).block.tree.edges := by rw [← (table B).selected_spec]; exact List.mem_toFinset.mpr he
      change (index.symm _,index.symm _,_)=(y,x,w) at hfields
      obtain ⟨hy,hrest⟩ := Prod.mk.inj hfields
      obtain ⟨hx,heq⟩ := Prod.mk.inj hrest
      have hx' := (index.apply_symm_apply _).symm.trans (congrArg index hx)
      have hy' := (index.apply_symm_apply _).symm.trans (congrArg index hy)
      exact ⟨B,_,_,e,hm,Or.inr ⟨rfl,rfl⟩,hx',hy',heq.le.trans hw⟩
  · rintro ⟨B,i,j,e,hm,hstep,hx,hy,hw⟩
    have he : e∈(table B).selected := by rw [← (table B).selected_spec] at hm; exact List.mem_toFinset.mp hm
    rcases hstep with ⟨hu,hv⟩|⟨hv,hu⟩
    · exact ⟨_,Or.inl ⟨B,hb B,e,he,by simp only [runtimeSelectedStateRecord,hu,hv,hx,hy,index.symm_apply_apply]⟩,hw⟩
    · exact ⟨_,Or.inr ⟨B,hb B,e,he,by simp only [runtimeSelectedStateRecord,hu,hv,hx,hy,index.symm_apply_apply]⟩,hw⟩

end SSSP.Local
