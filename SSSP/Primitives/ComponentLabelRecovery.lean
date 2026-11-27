import SSSP.Primitives.ReachableTightParents

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Read the retained component map and distance array. Outside components use
zero only as an internal finite placeholder; output flags are restored later. -/
noncomputable def loadComponentLabel {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) (v : Fin n) : Comp ℝ :=
  Comp.bind (Comp.emit .arrayRead (component v)) fun index =>
    Comp.bind (Comp.emit .branch index) fun index =>
      match index with
      | none => Comp.emit .realZero 0
      | some i => Comp.emit .arrayRead (labels i)

@[simp] theorem loadComponentLabel_val {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) (v : Fin n) :
    (loadComponentLabel component labels v).val = (component v).elim 0 labels := by
  cases h : component v <;> simp [loadComponentLabel,Comp.bind_val',Comp.emit_val,h]

@[simp] theorem loadComponentLabel_cost {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) (v : Fin n) : (loadComponentLabel component labels v).cost = 3 := by
  cases h : component v <;> simp [loadComponentLabel,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,h]

noncomputable def loadComponentLabelsLoop {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) : List (Fin n) → (Fin n → ℝ) → Comp (Fin n → ℝ)
  | [], out => Comp.pure out
  | v :: rest, out => Comp.bind (loadComponentLabel component labels v) fun value =>
      Comp.bind (Comp.emit .arrayWrite (Function.update out v value)) fun next =>
        loadComponentLabelsLoop component labels rest next

theorem loadComponentLabelsLoop_val {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) (vs : List (Fin n)) (out : Fin n → ℝ) (v : Fin n) :
    (loadComponentLabelsLoop component labels vs out).val v =
      if v ∈ vs then (component v).elim 0 labels else out v := by
  induction vs generalizing out with
  | nil => simp [loadComponentLabelsLoop]
  | cons w rest ih =>
    simp only [loadComponentLabelsLoop,Comp.bind_val',Comp.emit_val,loadComponentLabel_val,ih]
    by_cases hv : v∈rest
    · simp [hv]
    · by_cases he : v=w
      · subst w; simp [hv,Function.update_self]
      · simp [hv,he,Function.update_of_ne he]

theorem loadComponentLabelsLoop_cost {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) (vs : List (Fin n)) (out : Fin n → ℝ) :
    (loadComponentLabelsLoop component labels vs out).cost = 4*vs.length := by
  induction vs generalizing out with
  | nil => rfl
  | cons v rest ih =>
    simp only [loadComponentLabelsLoop,Comp.bind_cost',Comp.emit_cost,loadComponentLabel_cost,ih,List.length_cons]
    omega

noncomputable def loadComponentLabels {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) : Comp (Fin n → ℝ) :=
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
    Comp.bind (Comp.emitN .arrayWrite n (fun _ => zero)) fun out =>
      loadComponentLabelsLoop component labels (List.finRange n) out

@[simp] theorem loadComponentLabels_val {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) (v : Fin n) :
    (loadComponentLabels component labels).val v = (component v).elim 0 labels := by
  simp [loadComponentLabels,Comp.bind_val',Comp.emit_val,Comp.emitN_val,loadComponentLabelsLoop_val]

@[simp] theorem loadComponentLabels_cost {n k : ℕ} (component : Fin n → Option (Fin k))
    (labels : Fin k → ℝ) : (loadComponentLabels component labels).cost = 5*n+1 := by
  simp [loadComponentLabels,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,loadComponentLabelsLoop_cost]
  omega

/-- Write one output flag or the sum of original tree weights. -/
noncomputable def packComponentDistance {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) (v : Fin n) : Comp (WithTop ℝ) :=
  Comp.bind (Comp.emit .arrayRead (component v)) fun index =>
    Comp.bind (Comp.emit .branch index) fun index =>
      match index with
      | none => Comp.emit .realInf ⊤
      | some _ => Comp.bind (Comp.emit .arrayRead (values v).2) fun value =>
          Comp.emit .realCopy (value : WithTop ℝ)

@[simp] theorem packComponentDistance_val {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) (v : Fin n) :
    (packComponentDistance component values v).val =
      (component v).elim ⊤ (fun _ => ((values v).2 : WithTop ℝ)) := by
  cases h : component v <;> simp [packComponentDistance,Comp.bind_val',Comp.emit_val,h]

theorem packComponentDistance_cost {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) (v : Fin n) : (packComponentDistance component values v).cost ≤ 4 := by
  cases h : component v <;> simp [packComponentDistance,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,h]

noncomputable def packComponentDistancesLoop {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) : List (Fin n) → (Fin n → WithTop ℝ) → Comp (Fin n → WithTop ℝ)
  | [], out => Comp.pure out
  | v :: rest, out => Comp.bind (packComponentDistance component values v) fun value =>
      Comp.bind (Comp.emit .arrayWrite (Function.update out v value)) fun next =>
        packComponentDistancesLoop component values rest next

theorem packComponentDistancesLoop_val {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) (vs : List (Fin n)) (out : Fin n → WithTop ℝ) (v : Fin n) :
    (packComponentDistancesLoop component values vs out).val v =
      if v ∈ vs then (component v).elim ⊤ (fun _ => ((values v).2 : WithTop ℝ)) else out v := by
  induction vs generalizing out with
  | nil => simp [packComponentDistancesLoop]
  | cons w rest ih =>
    simp only [packComponentDistancesLoop,Comp.bind_val',Comp.emit_val,packComponentDistance_val,ih]
    by_cases hv : v∈rest
    · simp [hv]
    · by_cases he : v=w
      · subst w; simp [hv,Function.update_self]
      · simp [hv,he,Function.update_of_ne he]

theorem packComponentDistancesLoop_cost {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) (vs : List (Fin n)) (out : Fin n → WithTop ℝ) :
    (packComponentDistancesLoop component values vs out).cost ≤ 5*vs.length := by
  induction vs generalizing out with
  | nil => simp [packComponentDistancesLoop]
  | cons v rest ih =>
    have h:=packComponentDistance_cost component values v
    simp only [packComponentDistancesLoop,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    have hr:=ih (Function.update out v (packComponentDistance component values v).val)
    omega

noncomputable def packComponentDistances {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) : Comp (Fin n → WithTop ℝ) :=
  Comp.bind (Comp.emit .realInf (⊤ : WithTop ℝ)) fun infinity =>
    Comp.bind (Comp.emitN .arrayWrite n (fun _ => infinity)) fun out =>
      packComponentDistancesLoop component values (List.finRange n) out

@[simp] theorem packComponentDistances_val {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) (v : Fin n) :
    (packComponentDistances component values).val v =
      (component v).elim ⊤ (fun _ => ((values v).2 : WithTop ℝ)) := by
  simp [packComponentDistances,Comp.bind_val',Comp.emit_val,Comp.emitN_val,packComponentDistancesLoop_val]

theorem packComponentDistances_cost {n k : ℕ} (component : Fin n → Option (Fin k))
    (values : RootValues n) : (packComponentDistances component values).cost ≤ 6*n+1 := by
  have h:=packComponentDistancesLoop_cost component values (List.finRange n) (fun _=>⊤)
  simp only [List.length_finRange] at h
  simp only [packComponentDistances,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,Comp.emitN_cost,Comp.emitN_val]
  omega

end SSSP.Primitives
