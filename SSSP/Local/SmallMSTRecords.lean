import SSSP.Local.LocalSmallBranch
import SSSP.Local.RecordedJoinForest
import SSSP.Local.MSTThresholdConnectivity
import SSSP.Primitives.MSTSelection

/-! The small branch reads records only from the selected MST edge-ID array.
No sorting or enumeration of the full physical edge set occurs here. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable (G : PosGraph)

noncomputable def readSmallMSTRecords : List (Fin G.m) → Comp (List (LocalJoinRecord G.n))
  | []=>Comp.pure []
  | e::es=>Comp.bind (Comp.emit .arrayRead (G.u e)) fun u=>
      Comp.bind (Comp.emit .arrayRead (G.v e)) fun v=>
      Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight=>
      Comp.bind (readSmallMSTRecords es) fun tail=>Comp.emitN .arrayWrite 3 ((u,v,weight)::tail)

@[simp] theorem readSmallMSTRecords_val (edges : List (Fin G.m)) :
    (readSmallMSTRecords G edges).val=edges.map (fun e=>(G.u e,G.v e,G.w e)) := by
  induction edges with
  | nil=>rfl
  | cons e edges ih=>simp [readSmallMSTRecords,Comp.bind_val',Comp.emit_val,Comp.emitN_val,ih]

 theorem readSmallMSTRecords_cost (edges : List (Fin G.m)) :
    (readSmallMSTRecords G edges).cost=6*edges.length := by
  induction edges with
  | nil=>rfl
  | cons e edges ih=>simp [readSmallMSTRecords,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,Comp.emit_val,ih];omega

structure SmallMSTRecords where
  selection : MSTSelection G.toMultigraph G.connected G.n_pos
  records : List (LocalJoinRecord G.n)
  records_eq : records=selection.selected.map (fun e=>(G.u e,G.v e,G.w e))

noncomputable def buildSmallMSTRecords : Comp (SmallMSTRecords G) :=
  Comp.bind (buildMSTSelection G.toMultigraph G.connected G.n_pos) fun selection=>
    let records:=readSmallMSTRecords G selection.selected
    ⟨⟨selection,records.val,readSmallMSTRecords_val G _⟩,records.trace⟩

namespace SmallMSTRecords
variable {G} (data : SmallMSTRecords G)

 theorem selected_length : data.selection.selected.length+1=G.n := by
  have hc := data.selection.tree.card_edges G.n_pos
  rw [←data.selection.selected_spec,List.toFinset_card_of_nodup data.selection.selected_nodup] at hc
  exact hc

 theorem records_length : data.records.length+1=G.n := by
  rw [data.records_eq,List.length_map]
  exact data.selected_length

 theorem positive : ∀r∈data.records,0<r.2.2 := by
  intro r hr
  rw [data.records_eq,List.mem_map] at hr
  obtain ⟨e,he,rfl⟩ := hr
  exact G.w_pos e

 theorem selected_mem (e : Fin G.m) : e∈data.selection.selected ↔ e∈data.selection.tree.edges := by
  rw [←data.selection.selected_spec,List.mem_toFinset]

 theorem edge (W : ℝ) (x y : Fin G.n) :
    symmetricThresholdRecordEdge data.records W x y ↔ selectedTreeThresholdStep data.selection.tree W x y := by
  rw [data.records_eq]
  constructor
  · rintro ⟨w,hor,hw⟩
    rcases hor with hf|hb
    · obtain ⟨e,he,heq⟩ := List.mem_map.mp hf
      obtain ⟨hu,hv,hweight⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
      exact ⟨e,(data.selected_mem e).mp he,Or.inl ⟨hu,hv⟩,hweight ▸ hw⟩
    · obtain ⟨e,he,heq⟩ := List.mem_map.mp hb
      obtain ⟨hu,hv,hweight⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
      exact ⟨e,(data.selected_mem e).mp he,Or.inr ⟨hu,hv⟩,hweight ▸ hw⟩
  · rintro ⟨e,he,hstep,hw⟩
    refine ⟨G.w e,?_,hw⟩
    rcases hstep with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact Or.inl (List.mem_map.mpr ⟨e,(data.selected_mem e).mpr he,by rw [hu,hv]⟩)
    · exact Or.inr (List.mem_map.mpr ⟨e,(data.selected_mem e).mpr he,by rw [hu,hv]⟩)
end SmallMSTRecords
end SSSP.Local
