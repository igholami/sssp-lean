import SSSP.Primitives.KruskalMergeConstruction

/-! Assign fresh merge-node identifiers to a supplied sorted edge-record list.
Sorting is a separate stage; this pass reads each record and advances one word
counter. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

abbrev WeightedMergeRecord (n:ℕ) := Fin n × Fin n × ℝ

noncomputable def enumerateKruskalEventsAux {n k:ℕ} (offset:ℕ) :
    (records:List (WeightedMergeRecord n))→n+offset+records.length≤k→
      Comp (List (KruskalMergeEvent n k))
  | [],_=>Comp.pure []
  | record::rest,hcap=>
    let fields:=Comp.emitN .arrayRead 3 record
    let node:=Comp.emit .wordAdd (⟨n+offset,by simp only [List.length_cons] at hcap;omega⟩:Fin k)
    let next:=Comp.emit .wordAdd (offset+1)
    let tail:=enumerateKruskalEventsAux next.val rest (by
      change n+(offset+1)+rest.length≤k
      simp only [List.length_cons] at hcap
      omega)
    {val:={src:=fields.val.1,dst:=fields.val.2.1,node:=node.val,weight:=fields.val.2.2}::tail.val,
     trace:=fields.trace++node.trace++next.trace++tail.trace++[.arrayWrite]}

@[simp] theorem enumerateKruskalEventsAux_length {n k:ℕ} (offset:ℕ)
    (records:List (WeightedMergeRecord n)) (hcap:n+offset+records.length≤k) :
    (enumerateKruskalEventsAux offset records hcap).val.length=records.length := by
  induction records generalizing offset with
  | nil=>rfl
  | cons e rest ih=>
    simp only [enumerateKruskalEventsAux,List.length_cons,Comp.emit_val]
    rw [ih]

@[simp] theorem enumerateKruskalEventsAux_cost {n k:ℕ} (offset:ℕ)
    (records:List (WeightedMergeRecord n)) (hcap:n+offset+records.length≤k) :
    (enumerateKruskalEventsAux offset records hcap).cost=6*records.length := by
  induction records generalizing offset with
  | nil=>rfl
  | cons e rest ih=>
    change (List.length _)=_
    simp only [enumerateKruskalEventsAux,List.length_append,List.length_cons,List.length_nil,
      Comp.emitN,Comp.emit,List.length_replicate]
    change 3+1+1+(enumerateKruskalEventsAux (offset+1) rest _).cost+1=6*(rest.length+1)
    rw [ih]
    omega

/-- The enumeration preserves the full original edge record, including ties. -/
@[simp] theorem enumerateKruskalEventsAux_records {n k:ℕ} (offset:ℕ)
    (records:List (WeightedMergeRecord n)) (hcap:n+offset+records.length≤k) :
    (enumerateKruskalEventsAux offset records hcap).val.map (fun e=>(e.src,e.dst,e.weight))=records := by
  induction records generalizing offset with
  | nil=>rfl
  | cons e rest ih=>
    simp only [enumerateKruskalEventsAux,List.map_cons,Comp.emitN_val,Comp.emit_val]
    rw [ih]

/-- Every emitted node ID is at least the leaf count plus the initial offset. -/
theorem enumerateKruskalEventsAux_floor {n k:ℕ} (offset:ℕ)
    (records:List (WeightedMergeRecord n)) (hcap:n+offset+records.length≤k)
    (event:KruskalMergeEvent n k) (he:event∈(enumerateKruskalEventsAux offset records hcap).val) :
    n+offset≤event.node.val := by
  induction records generalizing offset with
  | nil=>cases he
  | cons record rest ih=>
    simp only [enumerateKruskalEventsAux,Comp.emitN_val,Comp.emit_val,List.mem_cons] at he
    rcases he with rfl | ht
    · exact le_rfl
    · have hh:=ih (offset+1) _ ht
      omega

/-- The counter value is exactly the record's list position plus the offset. -/
theorem enumerateKruskalEventsAux_node_at {n k:ℕ} (offset:ℕ)
    (records:List (WeightedMergeRecord n)) (hcap:n+offset+records.length≤k)
    (i:ℕ) (hi:i<records.length) :
    ((enumerateKruskalEventsAux offset records hcap).val[i]'(by
      rw [enumerateKruskalEventsAux_length];exact hi)).node.val=n+offset+i := by
  induction records generalizing offset i with
  | nil=>cases hi
  | cons record rest ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      simpa only [enumerateKruskalEventsAux,Comp.emitN_val,Comp.emit_val,List.getElem_cons_succ,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (offset+1) _ i (by simpa using hi)

theorem enumerateKruskalEventsAux_order {n k:ℕ} (offset:ℕ)
    (records:List (WeightedMergeRecord n)) (hcap:n+offset+records.length≤k) :
    (enumerateKruskalEventsAux offset records hcap).val.Pairwise (fun a b=>a.node.val<b.node.val) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi':i<records.length:=by simpa only [enumerateKruskalEventsAux_length] using hi
  have hj':j<records.length:=by simpa only [enumerateKruskalEventsAux_length] using hj
  rw [enumerateKruskalEventsAux_node_at offset records hcap i hi',
    enumerateKruskalEventsAux_node_at offset records hcap j hj']
  omega

/-- Allocate exactly one fresh merge ID per supplied record. -/
noncomputable def enumerateKruskalEvents {n:ℕ} (records:List (WeightedMergeRecord n)) :
    Comp (List (KruskalMergeEvent n (n+records.length))) :=
  enumerateKruskalEventsAux 0 records (by omega)

@[simp] theorem enumerateKruskalEvents_length {n:ℕ} (records:List (WeightedMergeRecord n)) :
    (enumerateKruskalEvents records).val.length=records.length := enumerateKruskalEventsAux_length _ _ _

@[simp] theorem enumerateKruskalEvents_cost {n:ℕ} (records:List (WeightedMergeRecord n)) :
    (enumerateKruskalEvents records).cost=6*records.length := enumerateKruskalEventsAux_cost _ _ _

@[simp] theorem enumerateKruskalEvents_records {n:ℕ} (records:List (WeightedMergeRecord n)) :
    (enumerateKruskalEvents records).val.map (fun e=>(e.src,e.dst,e.weight))=records :=
  enumerateKruskalEventsAux_records _ _ _

theorem enumerateKruskalEvents_order {n:ℕ} (records:List (WeightedMergeRecord n)) :
    (enumerateKruskalEvents records).val.Pairwise (fun a b=>a.node.val<b.node.val) :=
  enumerateKruskalEventsAux_order _ _ _

def enumeratedKruskalLeaf {n:ℕ} (records:List (WeightedMergeRecord n)) (v:Fin n) : Fin (n+records.length) :=
  Fin.castAdd records.length v

theorem enumerateKruskalEvents_leaf_floor {n:ℕ} (records:List (WeightedMergeRecord n)) :
    ∀event∈(enumerateKruskalEvents records).val, ∀v:Fin n,
      (enumeratedKruskalLeaf records v).val<event.node.val := by
  intro event he v
  have hh:=enumerateKruskalEventsAux_floor 0 records (by omega) event he
  have hv:=v.isLt
  change v.val<event.node.val
  omega

theorem enumerateKruskalEvents_nonneg {n:ℕ} (records:List (WeightedMergeRecord n))
    (hn:∀e∈records,0≤e.2.2) :
    ∀event∈(enumerateKruskalEvents records).val,0≤event.weight := by
  intro event he
  have hm:(event.src,event.dst,event.weight)∈
      (enumerateKruskalEvents records).val.map (fun e=>(e.src,e.dst,e.weight)) :=
    List.mem_map.mpr ⟨event,he,rfl⟩
  have hm':(event.src,event.dst,event.weight)∈records := by
    simpa only [enumerateKruskalEvents_records] using hm
  exact hn _ hm' 

theorem enumerateKruskalEvents_weight_order {n:ℕ} (records:List (WeightedMergeRecord n))
    (hs:records.Pairwise (fun a b=>a.2.2≤b.2.2)) :
    (enumerateKruskalEvents records).val.Pairwise (fun a b=>a.weight≤b.weight) := by
  have hh:((enumerateKruskalEvents records).val.map (fun e=>(e.src,e.dst,e.weight))).Pairwise
      (fun a b=>a.2.2≤b.2.2) := by rw [enumerateKruskalEvents_records];exact hs
  have hres:=List.pairwise_map.mp hh
  exact hres


theorem enumerateKruskalEvents_node_at {n:ℕ} (records:List (WeightedMergeRecord n))
    (i:ℕ) (hi:i<records.length) :
    ((enumerateKruskalEvents records).val[i]'(by rw [enumerateKruskalEvents_length];exact hi)).node.val=n+i := by
  simpa only [enumerateKruskalEvents,Nat.add_zero] using
    enumerateKruskalEventsAux_node_at 0 records (by omega) i hi

theorem enumeratedKruskalLeaf_injective {n:ℕ} (records:List (WeightedMergeRecord n)) :
    Function.Injective (enumeratedKruskalLeaf records) := by
  intro u v h
  apply Fin.ext
  have hh:=congrArg (fun x:Fin (n+records.length)=>x.val) h
  exact hh

/-- Materialize the leaf-identifier array by copying each original vertex ID. -/
def copyKruskalLeaves {n:ℕ} (extra:ℕ) :
    List (Fin n)→(Fin n→Fin (n+extra))→Comp (Fin n→Fin (n+extra))
  | [],table=>Comp.pure table
  | v::rest,table=>Comp.bind (Comp.emit .wordAdd (Fin.castAdd extra v)) fun identifier=>
      Comp.bind (Comp.emit .arrayWrite (Function.update table v identifier)) fun next=>
        copyKruskalLeaves extra rest next

theorem copyKruskalLeaves_val {n:ℕ} (extra:ℕ) (vertices:List (Fin n))
    (table:Fin n→Fin (n+extra)) (v:Fin n) :
    (copyKruskalLeaves extra vertices table).val v=
      if v∈vertices then Fin.castAdd extra v else table v := by
  induction vertices generalizing table with
  | nil=>simp [copyKruskalLeaves]
  | cons w rest ih=>
    simp only [copyKruskalLeaves,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm:v∈rest
    · simp [hm]
    · by_cases he:v=w
      · subst w;simp [hm,Function.update_self]
      · simp [hm,he,Function.update_of_ne he]

@[simp] theorem copyKruskalLeaves_cost {n:ℕ} (extra:ℕ) (vertices:List (Fin n))
    (table:Fin n→Fin (n+extra)) :
    (copyKruskalLeaves extra vertices table).cost=2*vertices.length := by
  induction vertices generalizing table with
  | nil=>rfl
  | cons v rest ih=>
    simp only [copyKruskalLeaves,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

def buildEnumeratedKruskalLeaves {n:ℕ} (records:List (WeightedMergeRecord n)) :
    Comp (Fin n→Fin (n+records.length)) :=
  copyKruskalLeaves records.length (List.finRange n) (Fin.castAdd records.length)

@[simp] theorem buildEnumeratedKruskalLeaves_val {n:ℕ} (records:List (WeightedMergeRecord n)) :
    (buildEnumeratedKruskalLeaves records).val=enumeratedKruskalLeaf records := by
  funext v
  simp [buildEnumeratedKruskalLeaves,copyKruskalLeaves_val,enumeratedKruskalLeaf]

@[simp] theorem buildEnumeratedKruskalLeaves_cost {n:ℕ} (records:List (WeightedMergeRecord n)) :
    (buildEnumeratedKruskalLeaves records).cost=2*n := by
  simp [buildEnumeratedKruskalLeaves]

end SSSP.Primitives
