import SSSP.Local.RuntimeBlockPartition

/-! Actual intrastate union-find components, packed runtime block IDs, and the
materialized state-to-block table. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

 def copyRuntimeBlockTable {n b : ℕ} (representative : Fin n → Fin n)
    (member : Fin n → Prop) (hm : ∀v,member (representative v)) (dense : {r:Fin n //member r} → Fin b) :
    List (Fin n) → (Fin n → Fin b) → Comp (Fin n → Fin b)
  | [],out => Comp.pure out
  | v::rest,out =>
      let label := Comp.emit .arrayRead (representative v)
      let identifier := Comp.emit .arrayRead (dense ⟨label.val,hm v⟩)
      let update := Comp.emit .arrayWrite (Function.update out v identifier.val)
      let tail := copyRuntimeBlockTable representative member hm dense rest update.val
      ⟨tail.val,label.trace++identifier.trace++update.trace++tail.trace⟩

 theorem copyRuntimeBlockTable_val {n b : ℕ} (representative : Fin n → Fin n)
    (member : Fin n → Prop) (hm : ∀v,member (representative v)) (dense : {r:Fin n //member r} → Fin b)
    (vs : List (Fin n)) (out : Fin n → Fin b) (v : Fin n) :
    (copyRuntimeBlockTable representative member hm dense vs out).val v =
      if v∈vs then dense ⟨representative v,hm v⟩ else out v := by
  induction vs generalizing out with
  | nil => simp [copyRuntimeBlockTable]
  | cons x rest ih =>
    simp only [copyRuntimeBlockTable,Comp.emit_val,ih]
    by_cases h : v∈rest
    · simp [h]
    · by_cases he : v=x
      · subst x; simp [h,Function.update_self]
      · simp [h,he,Function.update_of_ne he]

@[simp] theorem copyRuntimeBlockTable_cost {n b : ℕ} (representative : Fin n → Fin n)
    (member : Fin n → Prop) (hm : ∀v,member (representative v)) (dense : {r:Fin n //member r} → Fin b)
    (vs : List (Fin n)) (out : Fin n → Fin b) :
    (copyRuntimeBlockTable representative member hm dense vs out).cost=3*vs.length := by
  induction vs generalizing out with
  | nil => rfl
  | cons v rest ih =>
    simp only [copyRuntimeBlockTable,Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,
      Comp.emit_val,List.length_cons]
    change 1+1+1+(copyRuntimeBlockTable representative member hm dense rest _).cost=3*(rest.length+1)
    rw [ih]
    omega

noncomputable def buildRuntimeBlockPartition {n : ℕ} (index : StateVertex P ≃ Fin n)
    (arcs : List (StoredArcRecord P)) (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind) :
    Comp (RuntimeBlockPartition P index) := by
  let pairs := readIntrastatePairs P index arcs
  let labels := buildComponentLabels pairs.val
  let reps := collectComponentRepresentatives labels.val.representative (List.finRange n)
  have hfixed : ∀v,v∈reps.val ↔ labels.val.representative v=v := by
    intro v
    simp only [reps,collectComponentRepresentatives_val,List.mem_filter,List.mem_finRange,
      true_and,decide_eq_true_eq]
  have hmem : ∀v,labels.val.representative v∈reps.val :=
    fun v => (hfixed _).mpr (labels.val.idempotent v)
  have hnd : reps.val.Nodup := by
    dsimp only [reps]
    rw [collectComponentRepresentatives_val]
    exact (List.nodup_finRange n).filter _
  let packing := packVertices reps.val hnd
  let equiv := packing.val.equivSubtype hnd
  let blockId : Fin n → Fin packing.val.inverse.size :=
    fun v => equiv ⟨labels.val.representative v,hmem v⟩
  let first := index (P.inNativeState ⟨0,G.n_pos⟩)
  let initial := Comp.emitN .arrayWrite n (fun _ : Fin n => blockId first)
  let table := copyRuntimeBlockTable labels.val.representative (fun r=>r∈reps.val) hmem equiv (List.finRange n) initial.val
  have htable : ∀v,table.val v=blockId v := by
    intro v
    exact (copyRuntimeBlockTable_val labels.val.representative (fun r=>r∈reps.val) hmem equiv (List.finRange n) initial.val v).trans
      (if_pos (List.mem_finRange v))
  let result : RuntimeBlockPartition P index := {
    size := packing.val.inverse.size
    stateBlock := table.val
    representative := fun b => index.symm (equiv.symm b).val
    same_iff := by
      intro x y
      rw [htable,htable]
      change equiv _=equiv _ ↔ _
      rw [equiv.injective.eq_iff,Subtype.ext_iff]
      exact (labels.val.same_iff (index x) (index y)).trans (by
        simpa only [Equiv.symm_apply_apply] using intrastateUnion_iff P index arcs ha (index x) (index y))
    representative_eq := by
      intro b
      rw [htable]
      change equiv ⟨labels.val.representative (index (index.symm (equiv.symm b).val)),_⟩=b
      simp only [Equiv.apply_symm_apply]
      have hs : (⟨labels.val.representative (equiv.symm b).val,hmem _⟩ : {r:Fin n //r∈reps.val})=
          equiv.symm b := Subtype.ext ((hfixed _).mp (equiv.symm b).property)
      rw [hs,Equiv.apply_symm_apply]
  }
  exact ⟨result,pairs.trace++labels.trace++reps.trace++packing.trace++initial.trace++table.trace⟩

end SSSP.Local
