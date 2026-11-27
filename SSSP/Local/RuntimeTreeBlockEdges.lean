import SSSP.Local.RuntimeTreeBlockPacking
import SSSP.Local.RuntimeTreeBlockGraph

/-! Read intrastate edge records from the retained arc list, then translate
endpoints through the single global inverse member table. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams

abbrev RuntimeIntrastateRecord (n b : ℕ) := Fin b × Fin n × Fin n × ℝ

variable {G : PosGraph} (P : RadialParams G) {n b : ℕ}
  (index : StateVertex P ≃ Fin n) (block : Fin n → Fin b)

def readRuntimeIntrastateRecords : List (StoredArcRecord P) → Comp (List (RuntimeIntrastateRecord n b))
  | [] => Comp.pure []
  | r::rest =>
    Comp.bind (Comp.emit .arrayRead r.2.2) fun kind =>
    Comp.bind (Comp.emit .branch kind) fun kind =>
    Comp.bind (readRuntimeIntrastateRecords rest) fun tail =>
      match kind with
      | .intrastate e =>
        Comp.bind (Comp.emit .arrayRead (index r.1)) fun u =>
        Comp.bind (Comp.emit .arrayRead (index r.2.1)) fun v =>
        Comp.bind (Comp.emit .arrayRead (block u)) fun B =>
        Comp.bind (Comp.emit .arrayRead (G.w e)) fun w =>
          Comp.emit .arrayWrite ((B,u,v,w)::tail)
      | _ => Comp.pure tail

theorem readRuntimeIntrastateRecords_val (arcs : List (StoredArcRecord P)) :
    (readRuntimeIntrastateRecords P index block arcs).val = arcs.filterMap (fun r =>
      match r.2.2 with
      | .intrastate e => some (block (index r.1),index r.1,index r.2.1,G.w e)
      | _ => none) := by
  induction arcs with
  | nil => rfl
  | cons r rest ih =>
    simp only [readRuntimeIntrastateRecords,Comp.bind_val',Comp.emit_val,ih,List.filterMap_cons]
    cases r.2.2 <;> rfl

theorem readRuntimeIntrastateRecords_cost (arcs : List (StoredArcRecord P)) :
    (readRuntimeIntrastateRecords P index block arcs).cost ≤ 7*arcs.length := by
  induction arcs with
  | nil => rfl
  | cons r rest ih =>
    simp only [readRuntimeIntrastateRecords,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost]
    cases r.2.2 <;> simp only [Comp.bind_cost',Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

theorem readRuntimeIntrastateRecords_mem (arcs : List (StoredArcRecord P))
    (B : Fin b) (u v : Fin n) (w : ℝ) :
    (B,u,v,w)∈(readRuntimeIntrastateRecords P index block arcs).val ↔
      ∃x y e,(x,y,ArcKind.intrastate e)∈arcs ∧ B=block (index x) ∧ u=index x ∧ v=index y ∧ w=G.w e := by
  rw [readRuntimeIntrastateRecords_val,List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,y,kind⟩,hm,he⟩
    cases kind with
    | intrastate e =>
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      exact ⟨x,y,e,hm,he.1.symm,he.2.1.symm,he.2.2.1.symm,he.2.2.2.symm⟩
    | _ => cases he
  · rintro ⟨x,y,e,hm,hB,hu,hv,hw⟩
    exact ⟨(x,y,.intrastate e),hm,by simp only [hB,hu,hv,hw]⟩

def runtimeBlockLocalIndex (data : RuntimeMemberData block) (B : Fin b) (v : Fin n)
    (hv : block v=B) : Fin (data.members B).size :=
  ⟨data.index.position v,by obtain ⟨hb,_⟩ := data.index.valid v;simpa only [hv] using hb⟩

theorem runtimeBlockLocalIndex_at (data : RuntimeMemberData block) (B : Fin b) (v : Fin n)
    (hv : block v=B) : (data.members B)[(runtimeBlockLocalIndex block data B v hv).val]=v := by
  obtain ⟨_,he⟩ := data.index.valid v
  simpa only [runtimeBlockLocalIndex,hv] using he

def readRuntimeLocalEdges (data : RuntimeMemberData block) (B : Fin b) :
    (raw : List (Fin n × Fin n × ℝ)) →
    (∀r∈raw,block r.1=B ∧ block r.2.1=B ∧ 0≤r.2.2) →
    Comp (List (StoredRuntimeTreeEdge (data.members B).size))
  | [], _ => Comp.pure []
  | r::rest, hr =>
    Comp.bind (Comp.emitN .arrayRead 3 (⟨r,rfl⟩ : {fields // fields=r})) fun fields =>
    have hf := fields.property ▸ hr r (List.mem_cons_self ..)
    Comp.bind (Comp.emit .arrayRead (runtimeBlockLocalIndex block data B fields.val.1 hf.1)) fun u =>
    Comp.bind (Comp.emit .arrayRead (runtimeBlockLocalIndex block data B fields.val.2.1 hf.2.1)) fun v =>
    Comp.bind (readRuntimeLocalEdges data B rest (fun s hs => hr s (List.mem_cons_of_mem _ hs))) fun tail =>
      Comp.emitN .arrayWrite 3 ({source:=u,target:=v,weight:=fields.val.2.2,nonnegative:=hf.2.2}::tail)

theorem readRuntimeLocalEdges_values (data : RuntimeMemberData block) (B : Fin b)
    (raw : List (Fin n × Fin n × ℝ))
    (hr : ∀r∈raw,block r.1=B ∧ block r.2.1=B ∧ 0≤r.2.2) :
    (readRuntimeLocalEdges block data B raw hr).val.map (fun e =>
      ((data.members B)[e.source.val],(data.members B)[e.target.val],e.weight))=raw := by
  induction raw with
  | nil => rfl
  | cons r rest ih =>
    simp only [readRuntimeLocalEdges,Comp.bind_val',Comp.emitN_val,Comp.emit_val,List.map_cons,
      runtimeBlockLocalIndex_at,ih]

theorem readRuntimeLocalEdges_cost (data : RuntimeMemberData block) (B : Fin b)
    (raw : List (Fin n × Fin n × ℝ))
    (hr : ∀r∈raw,block r.1=B ∧ block r.2.1=B ∧ 0≤r.2.2) :
    (readRuntimeLocalEdges block data B raw hr).cost=8*raw.length := by
  induction raw with
  | nil => rfl
  | cons r rest ih =>
    simp only [readRuntimeLocalEdges,Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,ih,List.length_cons]
    omega

def buildRuntimeLocalEdgeArray (data : RuntimeMemberData block) (B : Fin b)
    (raw : List (Fin n × Fin n × ℝ))
    (hr : ∀r∈raw,block r.1=B ∧ block r.2.1=B ∧ 0≤r.2.2) :
    Comp (Array (StoredRuntimeTreeEdge (data.members B).size)) :=
  Comp.bind (readRuntimeLocalEdges block data B raw hr) fun edges => copyRuntimeMembers edges #[]

theorem buildRuntimeLocalEdgeArray_cost (data : RuntimeMemberData block) (B : Fin b)
    (raw : List (Fin n × Fin n × ℝ))
    (hr : ∀r∈raw,block r.1=B ∧ block r.2.1=B ∧ 0≤r.2.2) :
    (buildRuntimeLocalEdgeArray block data B raw hr).cost=9*raw.length := by
  have hn := congrArg List.length (readRuntimeLocalEdges_values block data B raw hr)
  simp only [List.length_map] at hn
  simp only [buildRuntimeLocalEdgeArray,Comp.bind_cost',readRuntimeLocalEdges_cost,copyRuntimeMembers_cost,hn]
  omega

theorem buildRuntimeLocalEdgeArray_values (data : RuntimeMemberData block) (B : Fin b)
    (raw : List (Fin n × Fin n × ℝ))
    (hr : ∀r∈raw,block r.1=B ∧ block r.2.1=B ∧ 0≤r.2.2) :
    (buildRuntimeLocalEdgeArray block data B raw hr).val.toList.map (fun e =>
      ((data.members B)[e.source.val],(data.members B)[e.target.val],e.weight))=raw := by
  simp only [buildRuntimeLocalEdgeArray,Comp.bind_val',copyRuntimeMembers_val,Array.toList_empty,List.nil_append]
  exact readRuntimeLocalEdges_values block data B raw hr

end SSSP.Local
