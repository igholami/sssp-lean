import SSSP.Outer.TreeBottleneckPropagation

/-! Linear preparation of weighted parent and child adjacency arrays. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical
variable {n : ℕ} (F : RootedTree n) (pw : Fin n → ℝ)

noncomputable def parentAdjSpec (vs : List (Fin n)) (u : Fin n) : List (Fin n × ℝ) :=
  if u ∈ vs then match F.parent u with | none => [] | some p => [(p,pw u)] else []

noncomputable def childAdjSpec (vs : List (Fin n)) (u : Fin n) : List (Fin n × ℝ) :=
  (vs.filter fun v => decide (F.parent v = some u)).map fun v => (v,pw v)

noncomputable def buildTreeAdjLists : List (Fin n) →
    Comp ((Fin n → List (Fin n × ℝ)) × (Fin n → List (Fin n × ℝ)))
  | [] => Comp.emitN .arrayWrite (2 * n) (fun _ => [], fun _ => [])
  | u :: us => Comp.bind (buildTreeAdjLists us) fun tables =>
      Comp.bind (Comp.emit .arrayRead (F.parent u)) fun parent =>
        Comp.bind (Comp.emit .branch parent) fun parent' =>
          match parent' with
          | none => Comp.emit .arrayWrite (Function.update tables.1 u [], tables.2)
          | some p => Comp.bind (Comp.emit .realCopy (pw u)) fun weight =>
              Comp.bind (Comp.emit .arrayRead (tables.2 p)) fun children =>
                Comp.emitN .arrayWrite 2
                  (Function.update tables.1 u [(p,weight)], Function.update tables.2 p ((u,weight) :: children))

theorem buildTreeAdjLists_val (vs : List (Fin n)) :
    (buildTreeAdjLists F pw vs).val = (parentAdjSpec F pw vs, childAdjSpec F pw vs) := by
  classical
  induction vs with
  | nil =>
    apply Prod.ext <;> funext u <;> simp [buildTreeAdjLists, parentAdjSpec, childAdjSpec]
  | cons u us ih =>
    simp only [buildTreeAdjLists, Comp.bind_val', Comp.emit_val, ih]
    cases hp : F.parent u with
    | none =>
      simp only [hp, Comp.emit_val]
      apply Prod.ext <;> funext v
      · by_cases hv : v = u
        · subst v; simp [parentAdjSpec, hp]
        · simp [parentAdjSpec, hv, eq_comm]
      · simp [childAdjSpec, hp]
    | some p =>
      simp only [hp, Comp.bind_val', Comp.emit_val, Comp.emitN_val]
      apply Prod.ext <;> funext v
      · by_cases hv : v = u
        · subst v; simp [parentAdjSpec, hp]
        · simp [parentAdjSpec, hv, eq_comm]
      · by_cases hv : v = p
        · subst v; simp [childAdjSpec, hp]
        · simp only [childAdjSpec, Function.update_of_ne hv, List.filter_cons, hp, Option.some.injEq]
          simp [hv, Ne.symm hv]

theorem buildTreeAdjLists_cost (vs : List (Fin n)) :
    (buildTreeAdjLists F pw vs).cost ≤ 2 * n + 6 * vs.length := by
  induction vs with
  | nil => simp [buildTreeAdjLists]
  | cons u us ih =>
    simp only [buildTreeAdjLists, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases hp : F.parent u <;>
      simp only [hp, Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost] <;> omega

theorem childAdjSpec_size :
    (∑ u : Fin n, (childAdjSpec F pw (List.finRange n) u).length) ≤ n := by
  classical
  have hc : ∀ u : Fin n, (childAdjSpec F pw (List.finRange n) u).length =
      ∑ v : Fin n, if F.parent v = some u then 1 else 0 := by
    intro u
    simp only [childAdjSpec, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    rw [show ((List.finRange n).filter (fun v => decide (F.parent v = some u))).toFinset =
      Finset.univ.filter (fun v => F.parent v = some u) by ext v; simp]
    rw [Finset.card_filter]
  simp_rw [hc]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _v : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro v _
      cases hp : F.parent v with
      | none => simp [hp]
      | some p => simp [hp, eq_comm]
    _ = n := by simp

theorem parentAdjSpec_size :
    (∑ u : Fin n, (parentAdjSpec F pw (List.finRange n) u).length) ≤ n := by
  classical
  calc
    _ ≤ ∑ _u : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro u _
      simp only [parentAdjSpec, List.mem_finRange, ↓reduceIte]
      cases F.parent u <;> simp
    _ = n := by simp

noncomputable def buildRootedBottleneckNetwork (hpw : ∀ v, 0 ≤ pw v) :
    Comp (RootedBottleneckNetwork n) := by
  classical
  let tables := buildTreeAdjLists F pw (List.finRange n)
  have heq := buildTreeAdjLists_val F pw (List.finRange n)
  exact
    { val :=
        { forest := F
          weight := pw
          weight_nonneg := hpw
          upAdj := tables.val.1
          downAdj := tables.val.2
          up_mem := by
            intro u v w
            change (v,w) ∈ tables.val.1 u ↔ _
            rw [show tables.val.1 = parentAdjSpec F pw (List.finRange n) from congrArg Prod.fst heq]
            simp only [parentAdjSpec, List.mem_finRange, ↓reduceIte]
            cases hp : F.parent u <;> simp [hp, eq_comm, and_comm]
          down_mem := by
            intro u v w
            change (v,w) ∈ tables.val.2 u ↔ _
            rw [show tables.val.2 = childAdjSpec F pw (List.finRange n) from congrArg Prod.snd heq]
            simp [childAdjSpec, eq_comm, and_comm]
          up_size := by
            rw [show tables.val.1 = parentAdjSpec F pw (List.finRange n) from congrArg Prod.fst heq]
            exact parentAdjSpec_size F pw
          down_size := by
            rw [show tables.val.2 = childAdjSpec F pw (List.finRange n) from congrArg Prod.snd heq]
            exact childAdjSpec_size F pw }
      trace := tables.trace }

theorem buildRootedBottleneckNetwork_cost (hpw : ∀ v, 0 ≤ pw v) :
    (buildRootedBottleneckNetwork F pw hpw).cost ≤ 8 * n := by
  change (buildTreeAdjLists F pw (List.finRange n)).cost ≤ 8 * n
  have h := buildTreeAdjLists_cost F pw (List.finRange n)
  simp only [List.length_finRange] at h
  omega

noncomputable def buildAndPropagateTree (hpw : ∀ v, 0 ≤ pw v)
    (seed : Fin n → WithTop ℝ) : Comp (Fin n → WithTop ℝ) :=
  Comp.bind (buildRootedBottleneckNetwork F pw hpw) fun network => network.propagate seed

theorem preparedTreeNetwork_mem (hpw : ∀ v, 0 ≤ pw v) (u v : Fin n) (w : ℝ) :
    (v,w) ∈ (buildRootedBottleneckNetwork F pw hpw).val.fullGraph.adj u ↔
      (F.parent u = some v ∧ w = pw u) ∨ (F.parent v = some u ∧ w = pw v) := by
  let network := (buildRootedBottleneckNetwork F pw hpw).val
  change (v,w) ∈ network.upAdj u ++ network.downAdj u ↔ _
  rw [List.mem_append, network.up_mem, network.down_mem]
  rfl

theorem buildAndPropagateTree_correct (hpw : ∀ v, 0 ≤ pw v)
    (seed : Fin n → WithTop ℝ) :
    ∀ v lo, lo ≤ (buildAndPropagateTree F pw hpw seed).val v ↔
      ∀ s (p : (buildRootedBottleneckNetwork F pw hpw).val.fullGraph.Walk s v),
        lo ≤ carryBottleneck p (seed s) :=
  (buildRootedBottleneckNetwork F pw hpw).val.propagate_correct seed

theorem buildAndPropagateTree_cost (hpw : ∀ v, 0 ≤ pw v)
    (seed : Fin n → WithTop ℝ) : (buildAndPropagateTree F pw hpw seed).cost ≤ 52 * n + 2 := by
  let network := (buildRootedBottleneckNetwork F pw hpw).val
  have hp := buildRootedBottleneckNetwork_cost F pw hpw
  have hs := network.propagate_cost seed
  unfold buildAndPropagateTree
  simp only [Comp.bind_cost']
  change (buildRootedBottleneckNetwork F pw hpw).cost + (network.propagate seed).cost ≤ _
  omega

end SSSP.Outer
