import SSSP.Local.ThresholdComponents

/-! Actual weighted join-event records. State-to-owner event weights are read
from the computed threshold table, and corridor events from retained cut edges. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

abbrev LocalJoinRecord (k : ℕ) := Fin k × Fin k × ℝ

noncomputable def localOwnerPivot (z : StateVertex (localRadialParams G T D)) :
    {p : Fin G.n // p ∈ D.A} :=
  ⟨D.owner ((localRadialParams G T D).statePhys z),D.owner_mem_A _⟩

noncomputable def thetaJoinRecord {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (z : StateVertex (localRadialParams G T D)) : Option (LocalJoinRecord k) :=
  match threshold z with
  | ⊤ => none
  | (value : ℝ) => some (index (.inl z),index (.inr (localOwnerPivot G T D z)),value)

noncomputable def buildThetaJoinRecords {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ) :
    List (StateVertex (localRadialParams G T D)) → Comp (List (LocalJoinRecord k))
  | [] => Comp.pure []
  | z::zs =>
      Comp.bind (Comp.emit .arrayRead (threshold z)) fun value =>
      Comp.bind (Comp.emit .branch value) fun value =>
      Comp.bind (buildThetaJoinRecords index threshold zs) fun tail =>
        match value with
        | ⊤ => Comp.pure tail
        | (weight : ℝ) =>
            Comp.bind (Comp.emit .arrayRead (localOwnerPivot G T D z)) fun owner =>
            Comp.bind (Comp.emit .arrayRead (index (.inl z))) fun source =>
            Comp.bind (Comp.emit .arrayRead (index (.inr owner))) fun target =>
            Comp.bind (Comp.emit .realCopy weight) fun weight =>
              Comp.emit .arrayWrite ((source,target,weight)::tail)

theorem buildThetaJoinRecords_val {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (zs : List (StateVertex (localRadialParams G T D))) :
    (buildThetaJoinRecords G T D index threshold zs).val = zs.filterMap (thetaJoinRecord G T D index threshold) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
      simp only [buildThetaJoinRecords,Comp.bind_val',Comp.emit_val]
      cases h : threshold z <;>
        simp [h,ih,thetaJoinRecord,Comp.bind_val',Comp.emit_val]

theorem buildThetaJoinRecords_cost {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (zs : List (StateVertex (localRadialParams G T D))) :
    (buildThetaJoinRecords G T D index threshold zs).cost ≤ 7*zs.length := by
  induction zs with
  | nil => simp [buildThetaJoinRecords,Comp.pure_cost]
  | cons z zs ih =>
      simp only [buildThetaJoinRecords,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
      cases threshold z <;> simp [Comp.bind_cost',Comp.emit_cost,Comp.pure_cost] <;> omega

theorem thetaJoinRecord_mem {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (zs : List (StateVertex (localRadialParams G T D))) (a b : Fin k) (w : ℝ) :
    (a,b,w) ∈ (buildThetaJoinRecords G T D index threshold zs).val ↔
      ∃ z ∈ zs, threshold z = (w : WithTop ℝ) ∧ a = index (.inl z) ∧
        b = index (.inr (localOwnerPivot G T D z)) := by
  rw [buildThetaJoinRecords_val,List.mem_filterMap]
  constructor
  · rintro ⟨z,hz,hr⟩
    unfold thetaJoinRecord at hr
    cases hv : threshold z with
    | top => simp [hv] at hr
    | coe value =>
        simp only [hv,Option.some.injEq,Prod.mk.injEq] at hr
        obtain ⟨ha,hb,hw⟩ := hr
        exact ⟨z,hz,by rw [hv,hw],ha.symm,hb.symm⟩
  · rintro ⟨z,hz,hv,ha,hb⟩
    exact ⟨z,hz,by simp [thetaJoinRecord,hv,ha,hb]⟩

noncomputable def corridorJoinRecord {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (e : Fin (reducedGraph G T).m) : LocalJoinRecord k :=
  (index (.inr ⟨D.owner ((reducedGraph G T).u e),D.owner_mem_A _⟩),
   index (.inr ⟨D.owner ((reducedGraph G T).v e),D.owner_mem_A _⟩),
   (reducedGraph G T).w e)

noncomputable def buildCorridorJoinRecords {k : ℕ} (index : JoinVertex G T D ≃ Fin k) :
    List (Fin (reducedGraph G T).m) → Comp (List (LocalJoinRecord k))
  | [] => Comp.pure []
  | e::es =>
      Comp.bind (Comp.emit .arrayRead ((reducedGraph G T).u e)) fun u =>
      Comp.bind (Comp.emit .arrayRead ((reducedGraph G T).v e)) fun v =>
      Comp.bind (Comp.emit .arrayRead (⟨D.owner u,D.owner_mem_A u⟩ : {p : Fin G.n // p ∈ D.A})) fun p =>
      Comp.bind (Comp.emit .arrayRead (⟨D.owner v,D.owner_mem_A v⟩ : {p : Fin G.n // p ∈ D.A})) fun q =>
      Comp.bind (Comp.emit .arrayRead (index (.inr p))) fun source =>
      Comp.bind (Comp.emit .arrayRead (index (.inr q))) fun target =>
      Comp.bind (Comp.emit .arrayRead ((reducedGraph G T).w e)) fun weight =>
      Comp.bind (buildCorridorJoinRecords index es) fun tail =>
        Comp.emit .arrayWrite ((source,target,weight)::tail)

@[simp] theorem buildCorridorJoinRecords_val {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (es : List (Fin (reducedGraph G T).m)) :
    (buildCorridorJoinRecords G T D index es).val = es.map (corridorJoinRecord G T D index) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [buildCorridorJoinRecords,Comp.bind_val',Comp.emit_val]
      rw [ih]
      rfl

@[simp] theorem buildCorridorJoinRecords_cost {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (es : List (Fin (reducedGraph G T).m)) :
    (buildCorridorJoinRecords G T D index es).cost = 8*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [buildCorridorJoinRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
      omega

noncomputable def buildTreeJoinRecords {k : ℕ} (index : JoinVertex G T D ≃ Fin k) :
    List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ) →
    Comp (List (LocalJoinRecord k))
  | [] => Comp.pure []
  | (x,y,w)::es =>
      Comp.bind (Comp.emit .arrayRead (index (.inl x))) fun source =>
      Comp.bind (Comp.emit .arrayRead (index (.inl y))) fun target =>
      Comp.bind (Comp.emit .realCopy w) fun weight =>
      Comp.bind (buildTreeJoinRecords index es) fun tail =>
        Comp.emit .arrayWrite ((source,target,weight)::tail)

@[simp] theorem buildTreeJoinRecords_val {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (es : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ)) :
    (buildTreeJoinRecords G T D index es).val = es.map (fun e => (index (.inl e.1),index (.inl e.2.1),e.2.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih => rcases e with ⟨x,y,w⟩; simp [buildTreeJoinRecords,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem buildTreeJoinRecords_cost {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (es : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ)) :
    (buildTreeJoinRecords G T D index es).cost = 4*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => rcases e with ⟨x,y,w⟩; simp [buildTreeJoinRecords,Comp.bind_cost',Comp.emit_cost,ih]; omega

def appendJoinRecords {k : ℕ} : List (LocalJoinRecord k) → List (LocalJoinRecord k) → Comp (List (LocalJoinRecord k))
  | [], tail => Comp.pure tail
  | r::rs, tail => Comp.bind (appendJoinRecords rs tail) fun rest => Comp.emit .arrayWrite (r::rest)

@[simp] theorem appendJoinRecords_val {k : ℕ} (rs tail : List (LocalJoinRecord k)) :
    (appendJoinRecords rs tail).val = rs++tail := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [appendJoinRecords,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem appendJoinRecords_cost {k : ℕ} (rs tail : List (LocalJoinRecord k)) :
    (appendJoinRecords rs tail).cost = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [appendJoinRecords,Comp.bind_cost',Comp.emit_cost,ih]

noncomputable def buildLocalJoinRecords {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    Comp (List (LocalJoinRecord k)) :=
  let treeRun := buildTreeJoinRecords G T D index trees
  let thetaRun := buildThetaJoinRecords G T D index threshold states
  let cutRun := buildCorridorJoinRecords G T D index cuts
  let tailRun := appendJoinRecords thetaRun.val cutRun.val
  let resultRun := appendJoinRecords treeRun.val tailRun.val
  ⟨resultRun.val,treeRun.trace ++ thetaRun.trace ++ cutRun.trace ++ tailRun.trace ++ resultRun.trace⟩

@[simp] theorem buildLocalJoinRecords_val {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    (buildLocalJoinRecords G T D index threshold trees states cuts).val =
      (buildTreeJoinRecords G T D index trees).val ++
      (buildThetaJoinRecords G T D index threshold states).val ++
      (buildCorridorJoinRecords G T D index cuts).val := by
  simp only [buildLocalJoinRecords,appendJoinRecords_val,List.append_assoc]

theorem buildLocalJoinRecords_cost {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    (buildLocalJoinRecords G T D index threshold trees states cuts).cost ≤
      5*trees.length + 8*states.length + 8*cuts.length := by
  have ht := buildThetaJoinRecords_cost G T D index threshold states
  have htl : (buildThetaJoinRecords G T D index threshold states).val.length ≤ states.length := by
    rw [buildThetaJoinRecords_val]
    exact List.length_filterMap_le _ _
  simp only [buildLocalJoinRecords,Comp.cost,List.length_append,appendJoinRecords_val]
  change (buildTreeJoinRecords G T D index trees).cost +
    (buildThetaJoinRecords G T D index threshold states).cost +
    (buildCorridorJoinRecords G T D index cuts).cost +
    (appendJoinRecords (buildThetaJoinRecords G T D index threshold states).val
      (buildCorridorJoinRecords G T D index cuts).val).cost +
    (appendJoinRecords (buildTreeJoinRecords G T D index trees).val
      ((buildThetaJoinRecords G T D index threshold states).val ++
        (buildCorridorJoinRecords G T D index cuts).val)).cost ≤ _
  simp only [appendJoinRecords_cost,buildTreeJoinRecords_cost,buildCorridorJoinRecords_cost,
    buildTreeJoinRecords_val,List.length_map]
  omega

end SSSP.Local
