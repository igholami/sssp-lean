import SSSP.Primitives.ParentDepthConstruction

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev RootValues (n : ℕ) := Fin n → ℝ × ℝ

/-- Propagate a bottleneck and a path sum using the stored parent array and
the caller's actual edge-weight and root-value reads. -/
noncomputable def rootValueStep {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight : Fin n → Comp ℝ) (readRoot : Fin n → Comp (ℝ × ℝ))
    (v : Fin n) (values : RootValues n) : Comp (RootValues n) :=
  Comp.bind (Comp.emit .arrayRead (parent v)) fun previous =>
    Comp.bind (Comp.emit .branch previous) fun previous =>
      match previous with
      | none => Comp.bind (readRoot v) fun base =>
          Comp.emitN .arrayWrite 2 (Function.update values v base)
      | some p => Comp.bind (readWeight v) fun weight =>
          Comp.bind (Comp.emitN .arrayRead 2 (values p)) fun old =>
            Comp.bind (Comp.realMax old.1 weight) fun bottleneck =>
              Comp.bind (Comp.realAdd old.2 weight) fun distance =>
                Comp.emitN .arrayWrite 2
                  (Function.update values v (bottleneck,distance))

@[simp] theorem rootValueStep_val {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight : Fin n → Comp ℝ) (readRoot : Fin n → Comp (ℝ × ℝ))
    (v z : Fin n) (values : RootValues n) :
    (rootValueStep parent readWeight readRoot v values).val z =
      if z = v then match parent v with
        | none => (readRoot v).val
        | some p => (max (values p).1 (readWeight v).val,
            (values p).2 + (readWeight v).val)
      else values z := by
  cases hp : parent v <;>
    simp [rootValueStep,Comp.bind_val',Comp.emit_val,Comp.emitN_val,
      Comp.realMax_val,Comp.realAdd_val,hp,Function.update_apply]

theorem rootValueStep_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight : Fin n → Comp ℝ) (readRoot : Fin n → Comp (ℝ × ℝ))
    (v : Fin n) (values : RootValues n) (W B : ℕ)
    (hw : (readWeight v).cost ≤ W) (hb : (readRoot v).cost ≤ B) :
    (rootValueStep parent readWeight readRoot v values).cost ≤ 10 + W + B := by
  cases hp : parent v <;>
    simp only [rootValueStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hp,
      Comp.emitN_cost,Comp.emitN_val,Comp.realMax_cost,Comp.realAdd_cost] <;> omega

noncomputable def rootValueLoop {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight : Fin n → Comp ℝ) (readRoot : Fin n → Comp (ℝ × ℝ)) :
    List (Fin n) → RootValues n → Comp (RootValues n)
  | [], values => Comp.pure values
  | v :: vs, values => Comp.bind (rootValueStep parent readWeight readRoot v values)
      fun next => rootValueLoop parent readWeight readRoot vs next

theorem rootValueLoop_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight : Fin n → Comp ℝ) (readRoot : Fin n → Comp (ℝ × ℝ))
    (vs : List (Fin n)) (values : RootValues n) (W B : ℕ)
    (hw : ∀ v, (readWeight v).cost ≤ W) (hb : ∀ v, (readRoot v).cost ≤ B) :
    (rootValueLoop parent readWeight readRoot vs values).cost ≤
      (10 + W + B) * vs.length := by
  induction vs generalizing values with
  | nil => simp [rootValueLoop]
  | cons v vs ih =>
    have h := rootValueStep_cost parent readWeight readRoot v values W B (hw v) (hb v)
    have ht := ih (rootValueStep parent readWeight readRoot v values).val
    simp only [rootValueLoop,Comp.bind_cost',List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem rootValueLoop_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight : Fin n → Comp ℝ) (readRoot : Fin n → Comp (ℝ × ℝ))
    (target : RootValues n)
    (hrec : ∀ v, target v = match parent v with
      | none => (readRoot v).val
      | some p => (max (target p).1 (readWeight v).val,
          (target p).2 + (readWeight v).val))
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (vs : List (Fin n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
    (values : RootValues n) (hi : ∀ v, v ∉ vs → values v = target v) :
    (rootValueLoop parent readWeight readRoot vs values).val = target := by
  induction vs generalizing values with
  | nil => funext v; exact hi v (by simp)
  | cons v vs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    have hparent : ∀ p, parent v = some p → values p = target p := by
      intro p hp
      apply hi
      intro hh
      have hl := hrank v p hp
      rcases List.mem_cons.mp hh with rfl | hh
      · omega
      · have := hhead p hh; omega
    have hv : (rootValueStep parent readWeight readRoot v values).val v = target v := by
      rw [rootValueStep_val,if_pos rfl,hrec]
      cases hp : parent v with
      | none => rfl
      | some p => simp only [hparent p hp]
    simp only [rootValueLoop,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases hzv : z = v
    · subst z; exact hv
    · rw [rootValueStep_val,if_neg hzv]
      exact hi z (by simp [hzv,hz])

noncomputable def scaleRootValues {n : ℕ} (c : ℝ) (values : RootValues n) : RootValues n :=
  fun v => (c * (values v).1,c * (values v).2)

theorem rootValueLoop_distance_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight : Fin n → Comp ℝ) (readRoot : Fin n → Comp (ℝ × ℝ))
    (target : Fin n → ℝ)
    (hrec : ∀ v, target v = match parent v with
      | none => (readRoot v).val.2
      | some p => target p + (readWeight v).val)
    (rank : Fin n → ℕ) (hrank : ∀ v p, parent v = some p → rank p < rank v)
    (vs : List (Fin n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
    (values : RootValues n) (hi : ∀ v, v ∉ vs → (values v).2 = target v) :
    ∀ v, ((rootValueLoop parent readWeight readRoot vs values).val v).2 = target v := by
  induction vs generalizing values with
  | nil => intro v; exact hi v (by simp)
  | cons v vs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    have hparent : ∀ p, parent v = some p → (values p).2 = target p := by
      intro p hp
      apply hi
      intro hh
      have hl := hrank v p hp
      rcases List.mem_cons.mp hh with rfl | hh
      · omega
      · have := hhead p hh; omega
    have hv : ((rootValueStep parent readWeight readRoot v values).val v).2 = target v := by
      rw [rootValueStep_val,if_pos rfl,hrec]
      cases hp : parent v with
      | none => rfl
      | some p => exact congrArg (fun x => x+(readWeight v).val) (hparent p hp)
    simp only [rootValueLoop,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases hzv : z = v
    · subst z; exact hv
    · rw [rootValueStep_val,if_neg hzv]
      exact hi z (by simp [hzv,hz])

theorem rootValueStep_scale {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight scaledWeight : Fin n → Comp ℝ)
    (readRoot scaledRoot : Fin n → Comp (ℝ × ℝ))
    (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ v, (scaledWeight v).val = c * (readWeight v).val)
    (hb : ∀ v, (scaledRoot v).val =
      (c * (readRoot v).val.1,c * (readRoot v).val.2))
    (v : Fin n) (values : RootValues n) :
    (rootValueStep parent scaledWeight scaledRoot v (scaleRootValues c values)).val =
      scaleRootValues c (rootValueStep parent readWeight readRoot v values).val := by
  funext z
  simp only [rootValueStep_val,scaleRootValues]
  by_cases hz : z = v
  · subst z
    simp only [ite_true]
    cases hp : parent v <;>
      simp [hp,hw,hb,mul_max_of_nonneg,mul_add,hc]
  · simp [hz]

theorem rootValueLoop_scale {n : ℕ} (parent : Fin n → Option (Fin n))
    (readWeight scaledWeight : Fin n → Comp ℝ)
    (readRoot scaledRoot : Fin n → Comp (ℝ × ℝ))
    (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ v, (scaledWeight v).val = c * (readWeight v).val)
    (hb : ∀ v, (scaledRoot v).val =
      (c * (readRoot v).val.1,c * (readRoot v).val.2))
    (vs : List (Fin n)) (values : RootValues n) :
    (rootValueLoop parent scaledWeight scaledRoot vs (scaleRootValues c values)).val =
      scaleRootValues c (rootValueLoop parent readWeight readRoot vs values).val := by
  induction vs generalizing values with
  | nil => rfl
  | cons v vs ih =>
    simp only [rootValueLoop,Comp.bind_val']
    rw [rootValueStep_scale parent readWeight scaledWeight readRoot scaledRoot c hc hw hb]
    exact ih _

/-- Reuse an already computed parent-first order; the root callback supplies
stored initial labels without recovering an unscaled value by division. -/
noncomputable def buildRootValues {n : ℕ} (parent : Fin n → Option (Fin n))
    (order : ParentOrder parent) (readWeight : Fin n → Comp ℝ)
    (readRoot : Fin n → Comp (ℝ × ℝ)) : Comp (RootValues n) :=
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
    Comp.bind (Comp.emitN .arrayWrite (2*n) (fun _ => (zero,zero))) fun initial =>
      rootValueLoop parent readWeight readRoot order.vertices initial

theorem buildRootValues_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (order : ParentOrder parent) (readWeight : Fin n → Comp ℝ)
    (readRoot : Fin n → Comp (ℝ × ℝ)) (target : RootValues n)
    (hrec : ∀ v, target v = match parent v with
      | none => (readRoot v).val
      | some p => (max (target p).1 (readWeight v).val,
          (target p).2 + (readWeight v).val)) :
    (buildRootValues parent order readWeight readRoot).val = target := by
  have hnd := order.perm.symm.nodup (List.nodup_finRange n)
  have hsort : order.vertices.Pairwise fun u v =>
      order.vertices.idxOf u < order.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  change (rootValueLoop parent readWeight readRoot order.vertices (fun _ => (0,0))).val = target
  apply rootValueLoop_correct parent readWeight readRoot target hrec
    (fun v => order.vertices.idxOf v) order.before order.vertices hsort
  intro v hv
  exact False.elim (hv (order.perm.mem_iff.mpr (List.mem_finRange v)))

theorem buildRootValues_cost {n : ℕ} (parent : Fin n → Option (Fin n))
    (order : ParentOrder parent) (readWeight : Fin n → Comp ℝ)
    (readRoot : Fin n → Comp (ℝ × ℝ)) (W B : ℕ)
    (hw : ∀ v, (readWeight v).cost ≤ W) (hb : ∀ v, (readRoot v).cost ≤ B) :
    (buildRootValues parent order readWeight readRoot).cost ≤ (12+W+B)*n+1 := by
  have h := rootValueLoop_cost parent readWeight readRoot order.vertices
    (fun _ => (0,0)) W B hw hb
  have hl : order.vertices.length = n := by
    simpa only [List.length_finRange] using order.perm.length_eq
  rw [hl] at h
  simp only [buildRootValues,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
    Comp.emitN_cost,Comp.emitN_val]
  nlinarith

theorem buildRootValues_distance_correct {n : ℕ} (parent : Fin n → Option (Fin n))
    (order : ParentOrder parent) (readWeight : Fin n → Comp ℝ)
    (readRoot : Fin n → Comp (ℝ × ℝ)) (target : Fin n → ℝ)
    (hrec : ∀ v, target v = match parent v with
      | none => (readRoot v).val.2
      | some p => target p + (readWeight v).val) :
    ∀ v, ((buildRootValues parent order readWeight readRoot).val v).2 = target v := by
  have hnd := order.perm.symm.nodup (List.nodup_finRange n)
  have hsort : order.vertices.Pairwise fun u v =>
      order.vertices.idxOf u < order.vertices.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  change ∀ v, ((rootValueLoop parent readWeight readRoot order.vertices
    (fun _ => (0,0))).val v).2 = target v
  apply rootValueLoop_distance_correct parent readWeight readRoot target hrec
    (fun v => order.vertices.idxOf v) order.before order.vertices hsort
  intro v hv
  exact False.elim (hv (order.perm.mem_iff.mpr (List.mem_finRange v)))

theorem buildRootValues_scale {n : ℕ} (parent : Fin n → Option (Fin n))
    (order : ParentOrder parent) (readWeight scaledWeight : Fin n → Comp ℝ)
    (readRoot scaledRoot : Fin n → Comp (ℝ × ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (hw : ∀ v, (scaledWeight v).val = c * (readWeight v).val)
    (hb : ∀ v, (scaledRoot v).val =
      (c * (readRoot v).val.1,c * (readRoot v).val.2)) :
    (buildRootValues parent order scaledWeight scaledRoot).val =
      scaleRootValues c (buildRootValues parent order readWeight readRoot).val := by
  simp only [buildRootValues,Comp.bind_val',Comp.emit_val,Comp.emitN_val]
  have hz : scaleRootValues c (fun (_ : Fin n) => (0,0)) = fun _ => (0,0) := by
    funext v; simp [scaleRootValues]
  conv_lhs => rw [← hz]
  exact rootValueLoop_scale parent readWeight scaledWeight readRoot scaledRoot c hc hw hb _ _

end SSSP.Primitives
