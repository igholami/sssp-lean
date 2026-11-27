import SSSP.Primitives.PackedVertices

/-! Project reachable vertices by reading the retained reachability, component
representative and dense-index arrays. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives
variable {n : ℕ} (visited : Fin n → Bool) (representative : Fin n → Fin n)
  (reps : List (Fin n)) (packed : PackedVertexData reps)
  (hpresent : ∀v,visited v=true → representative v∈reps)

def storedZeroProjectionTarget (v : Fin n) : Option (Fin packed.inverse.size) :=
  if hv : visited v=true then some (packed.identifier (representative v) (hpresent v hv)) else none

def readStoredZeroProjection (v : Fin n) : Comp (Option (Fin packed.inverse.size)) :=
  Comp.bind (Comp.emit .arrayRead (⟨visited v,rfl⟩ : {flag // flag=visited v})) fun flag =>
  Comp.bind (Comp.emit .branch flag) fun flag =>
    if hk : flag.val=true then
      have hv : visited v=true := flag.property.symm.trans hk
      Comp.bind (Comp.emit .arrayRead (⟨representative v,rfl⟩ : {stored // stored=representative v})) fun stored =>
      have hm : stored.val∈reps := by rw [stored.property];exact hpresent v hv
      Comp.bind (Comp.emit .arrayRead (packed.identifier stored.val hm)) fun identifier =>
        Comp.pure (some identifier)
    else Comp.pure none

theorem readStoredZeroProjection_val (v : Fin n) :
    (readStoredZeroProjection visited representative reps packed hpresent v).val =
      storedZeroProjectionTarget visited representative reps packed hpresent v := by
  unfold readStoredZeroProjection storedZeroProjectionTarget
  dsimp only [Comp.bind,Comp.emit,Comp.pure]
  split_ifs <;> rfl

theorem readStoredZeroProjection_cost (v : Fin n) :
    (readStoredZeroProjection visited representative reps packed hpresent v).cost≤4 := by
  unfold readStoredZeroProjection
  dsimp only [Comp.bind,Comp.emit,Comp.pure]
  split_ifs <;> norm_num [Comp.cost]

def copyStoredZeroProjection : List (Fin n) → (Fin n → Option (Fin packed.inverse.size)) →
    Comp (Fin n → Option (Fin packed.inverse.size))
  | [], cache => Comp.pure cache
  | v::rest, cache =>
    Comp.bind (readStoredZeroProjection visited representative reps packed hpresent v) fun identifier =>
    Comp.bind (Comp.emit .arrayWrite (Function.update cache v identifier)) fun next =>
      copyStoredZeroProjection rest next

theorem copyStoredZeroProjection_val
    (todo : List (Fin n)) (cache : Fin n → Option (Fin packed.inverse.size)) (v : Fin n) :
    (copyStoredZeroProjection visited representative reps packed hpresent todo cache).val v =
      if v∈todo then storedZeroProjectionTarget visited representative reps packed hpresent v else cache v := by
  induction todo generalizing cache with
  | nil => simp [copyStoredZeroProjection]
  | cons x rest ih =>
    simp only [copyStoredZeroProjection,Comp.bind_val',Comp.emit_val,readStoredZeroProjection_val,ih]
    by_cases hr : v∈rest
    · simp only [hr,List.mem_cons,or_true,ite_true]
    · simp only [hr,List.mem_cons,or_false,ite_false]
      by_cases he : v=x
      · subst x;simp only [Function.update_self,ite_true]
      · simp only [he,ite_false,Function.update_of_ne he]

theorem copyStoredZeroProjection_cost
    (todo : List (Fin n)) (cache : Fin n → Option (Fin packed.inverse.size)) :
    (copyStoredZeroProjection visited representative reps packed hpresent todo cache).cost≤5*todo.length := by
  induction todo generalizing cache with
  | nil => rfl
  | cons v rest ih =>
    have hv := readStoredZeroProjection_cost visited representative reps packed hpresent v
    simp only [copyStoredZeroProjection,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,List.length_cons]
    have ht := ih (Function.update cache v (readStoredZeroProjection visited representative reps packed hpresent v).val)
    omega

def buildStoredZeroProjection : Comp (Fin n → Option (Fin packed.inverse.size)) :=
  Comp.bind (Comp.emitN .arrayWrite n (fun _ => none)) fun initial =>
    copyStoredZeroProjection visited representative reps packed hpresent (List.finRange n) initial

theorem buildStoredZeroProjection_val (v : Fin n) :
    (buildStoredZeroProjection visited representative reps packed hpresent).val v =
      storedZeroProjectionTarget visited representative reps packed hpresent v := by
  simp only [buildStoredZeroProjection,Comp.bind_val',Comp.emitN_val,copyStoredZeroProjection_val,
    List.mem_finRange,ite_true]

theorem buildStoredZeroProjection_cost :
    (buildStoredZeroProjection visited representative reps packed hpresent).cost≤6*n := by
  have h := copyStoredZeroProjection_cost visited representative reps packed hpresent
    (List.finRange n) (fun _ => none)
  simp only [List.length_finRange] at h
  simp only [buildStoredZeroProjection,Comp.bind_cost',Comp.emitN_val,Comp.emitN_cost]
  omega

end SSSP.Outer
