import SSSP.Primitives.UnionFind
import SSSP.Model.Graph

/-! Connected-component representatives computed from retained edge records. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Read every requested representative using path compression and retain the
returned roots in an indexed array. -/
def findComponentRoots {n : ℕ} : UFState n → List (Fin n) →
    Comp (UFState n × (Fin n → Fin n))
  | s, [] => Comp.emitN .arrayWrite n (s,id)
  | s, v :: rest =>
      Comp.bind (ufFind s v) fun found =>
      Comp.bind (findComponentRoots found.2 rest) fun tail =>
        Comp.emit .arrayWrite (tail.1,Function.update tail.2 v found.1)

theorem findComponentRoots_spec {n : ℕ} :
    ∀ (vs : List (Fin n)) (s : UFState n), UFInv s →
      UFInv (findComponentRoots s vs).val.1 ∧
      (∀ v, rootOf (findComponentRoots s vs).val.1 v = rootOf s v) ∧
      (∀ v ∈ vs, (findComponentRoots s vs).val.2 v = rootOf s v) := by
  intro vs
  induction vs with
  | nil => intro s hs; exact ⟨hs,fun _ => rfl,by simp⟩
  | cons v rest ih =>
    intro s hs
    have hf := ufFind_spec hs v
    have ht := ih (ufFind s v).val.2 hf.2.2.2.2.1
    simp only [findComponentRoots,Comp.bind_val',Comp.emit_val]
    refine ⟨ht.1,fun x => (ht.2.1 x).trans (hf.2.2.2.1 x),?_⟩
    intro x hx
    by_cases heq : x = v
    · subst x
      simpa only [Function.update_self] using hf.1
    · rw [Function.update_of_ne heq]
      exact (ht.2.2 x ((List.mem_cons.mp hx).resolve_left heq)).trans (hf.2.2.2.1 x)

theorem findComponentRoots_amortized {n : ℕ} (hn : 1 ≤ n) :
    ∀ (vs : List (Fin n)) (s : UFState n), UFInv s →
      (findComponentRoots s vs).cost + 3 * ufPotential s ≤
        n + 12 * vs.length + 3 * ufPotential (findComponentRoots s vs).val.1 := by
  intro vs
  induction vs with
  | nil => intro s hs; simp [findComponentRoots]
  | cons v rest ih =>
    intro s hs
    have hf := ufFind_spec hs v
    have hc := ufFind_amortized hs hn v
    have ht := ih (ufFind s v).val.2 hf.2.2.2.2.1
    simp only [findComponentRoots,Comp.bind_cost',Comp.emit_cost,Comp.bind_val',Comp.emit_val,List.length_cons]
    omega

/-- Word comparison selects a minimum vertex identifier. -/
def chooseComponentMinimum {n : ℕ} (v : Fin n) : Option (Fin n) → Comp (Fin n)
  | none => Comp.pure v
  | some old => Comp.bind (Comp.emit .wordCmp (decide (v ≤ old))) fun smaller =>
      if smaller then Comp.pure v else Comp.pure old

@[simp] theorem chooseComponentMinimum_val {n : ℕ} (v : Fin n) (old : Option (Fin n)) :
    (chooseComponentMinimum v old).val = old.elim v (fun x => min v x) := by
  cases old with
  | none => rfl
  | some x => simp [chooseComponentMinimum,min_def] <;> split_ifs <;> rfl

theorem chooseComponentMinimum_cost {n : ℕ} (v : Fin n) (old : Option (Fin n)) :
    (chooseComponentMinimum v old).cost ≤ 1 := by
  cases old with
  | none => simp [chooseComponentMinimum]
  | some x =>
    simp only [chooseComponentMinimum,Comp.bind_cost',Comp.emit_cost]
    split_ifs <;> simp

/-- Proof-only minimum specification for one bucket. -/
def componentMinimumSpec {n : ℕ} (roots : Fin n → Fin n) :
    List (Fin n) → Fin n → Option (Fin n)
  | [], _ => none
  | v :: rest, r => if roots v = r then
      some ((componentMinimumSpec roots rest r).elim v (fun x => min v x))
    else componentMinimumSpec roots rest r

/-- Compute all bucket minima together, without searching across buckets. -/
def scanComponentMinima {n : ℕ} (roots : Fin n → Fin n) :
    List (Fin n) → Comp (Fin n → Option (Fin n))
  | [] => Comp.emitN .arrayWrite n (fun _ => none)
  | v :: rest =>
      Comp.bind (scanComponentMinima roots rest) fun minima =>
      Comp.bind (Comp.emit .arrayRead (roots v)) fun r =>
      Comp.bind (Comp.emit .arrayRead (minima r)) fun old =>
      Comp.bind (chooseComponentMinimum v old) fun chosen =>
        Comp.emit .arrayWrite (Function.update minima r (some chosen))

theorem scanComponentMinima_val {n : ℕ} (roots : Fin n → Fin n) (vs : List (Fin n)) :
    (scanComponentMinima roots vs).val = componentMinimumSpec roots vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    funext r
    simp only [scanComponentMinima,Comp.bind_val',Comp.emit_val,chooseComponentMinimum_val,ih,
      componentMinimumSpec]
    by_cases h : r = roots v
    · subst r
      simp only [Function.update_self,↓reduceIte]
    · simp only [Function.update_of_ne h,Ne.symm h,↓reduceIte]

theorem scanComponentMinima_cost {n : ℕ} (roots : Fin n → Fin n) (vs : List (Fin n)) :
    (scanComponentMinima roots vs).cost ≤ n + 4 * vs.length := by
  induction vs with
  | nil => simp [scanComponentMinima]
  | cons v rest ih =>
    have hc := chooseComponentMinimum_cost v ((scanComponentMinima roots rest).val (roots v))
    simp only [scanComponentMinima,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    omega

theorem componentMinimumSpec_mem {n : ℕ} (roots : Fin n → Fin n) :
    ∀ (vs : List (Fin n)) (r m : Fin n), componentMinimumSpec roots vs r = some m →
      m ∈ vs ∧ roots m = r := by
  intro vs
  induction vs with
  | nil => intro r m hm; simp [componentMinimumSpec] at hm
  | cons v rest ih =>
    intro r m hm
    by_cases hv : roots v = r
    · cases ht : componentMinimumSpec roots rest r with
      | none =>
        have heq : v = m := by simpa [componentMinimumSpec,hv,ht] using hm
        subst m
        exact ⟨List.mem_cons_self,hv⟩
      | some old =>
        have ho := ih r old ht
        have heq : min v old = m := by simpa [componentMinimumSpec,hv,ht] using hm
        by_cases hle : v ≤ old
        · rw [min_eq_left hle] at heq
          subst m
          exact ⟨List.mem_cons_self,hv⟩
        · rw [min_eq_right (le_of_lt (lt_of_not_ge hle))] at heq
          subst m
          exact ⟨List.mem_cons_of_mem _ ho.1,ho.2⟩
    · simp only [componentMinimumSpec,hv,↓reduceIte] at hm
      obtain ⟨hmem,hr⟩ := ih r m hm
      exact ⟨List.mem_cons_of_mem _ hmem,hr⟩

theorem componentMinimumSpec_bound {n : ℕ} (roots : Fin n → Fin n) :
    ∀ (vs : List (Fin n)) (r w : Fin n), w ∈ vs → roots w = r →
      ∃ m, componentMinimumSpec roots vs r = some m ∧ m ≤ w := by
  intro vs
  induction vs with
  | nil => intro r w hw; simp at hw
  | cons v rest ih =>
    intro r w hw hr
    by_cases hv : roots v = r
    · cases ht : componentMinimumSpec roots rest r with
      | none =>
        have hwv : w = v := by
          rcases List.mem_cons.mp hw with heq | hm
          · exact heq
          · obtain ⟨m,heq,_⟩ := ih r w hm hr
            rw [ht] at heq
            cases heq
        subst w
        exact ⟨v,by simp [componentMinimumSpec,hv,ht],le_refl _⟩
      | some old =>
        refine ⟨min v old,by simp [componentMinimumSpec,hv,ht],?_⟩
        rcases List.mem_cons.mp hw with rfl | hm
        · exact min_le_left _ _
        · obtain ⟨m,heq,hbound⟩ := ih r w hm hr
          have heq' : old = m := Option.some.inj (ht.symm.trans heq)
          subst m
          exact (min_le_right _ _).trans hbound
    · have hwrest : w ∈ rest := by
        rcases List.mem_cons.mp hw with rfl | hm
        · exact False.elim (hv hr)
        · exact hm
      obtain ⟨m,hm,hbound⟩ := ih r w hwrest hr
      exact ⟨m,by simpa only [componentMinimumSpec,hv,↓reduceIte] using hm,hbound⟩

/-- Read the minimum retained in the bucket of every vertex. -/
def scatterComponentMinima {n : ℕ} (roots : Fin n → Fin n)
    (minima : Fin n → Option (Fin n)) : List (Fin n) → Comp (Fin n → Fin n)
  | [] => Comp.emitN .arrayWrite n id
  | v :: rest =>
      Comp.bind (scatterComponentMinima roots minima rest) fun labels =>
      Comp.bind (Comp.emit .arrayRead (roots v)) fun r =>
      Comp.bind (Comp.emit .arrayRead (minima r)) fun chosen =>
        Comp.emit .arrayWrite (Function.update labels v (chosen.getD v))

theorem scatterComponentMinima_val {n : ℕ} (roots : Fin n → Fin n)
    (minima : Fin n → Option (Fin n)) (vs : List (Fin n)) (v : Fin n) :
    (scatterComponentMinima roots minima vs).val v =
      if v ∈ vs then (minima (roots v)).getD v else v := by
  induction vs with
  | nil => simp [scatterComponentMinima]
  | cons w rest ih =>
    simp only [scatterComponentMinima,Comp.bind_val',Comp.emit_val]
    by_cases h : v = w
    · subst v; simp
    · simp [Function.update_of_ne h,ih,h]

theorem scatterComponentMinima_cost {n : ℕ} (roots : Fin n → Fin n)
    (minima : Fin n → Option (Fin n)) (vs : List (Fin n)) :
    (scatterComponentMinima roots minima vs).cost = n + 3 * vs.length := by
  induction vs with
  | nil => simp [scatterComponentMinima]
  | cons v rest ih =>
    simp only [scatterComponentMinima,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega


/-- Convert the retained endpoint records to executable union operations. -/
def buildComponentUnions {n : ℕ} : List (Fin n × Fin n) → Comp (List (UFOp n))
  | [] => Comp.pure []
  | p :: rest =>
      Comp.bind (Comp.emit .arrayRead p.1) fun u =>
      Comp.bind (Comp.emit .arrayRead p.2) fun v =>
      Comp.bind (buildComponentUnions rest) fun tail =>
        Comp.emit .arrayWrite (UFOp.union u v :: tail)

@[simp] theorem buildComponentUnions_val {n : ℕ} (edges : List (Fin n × Fin n)) :
    (buildComponentUnions edges).val = edges.map (fun p => UFOp.union p.1 p.2) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildComponentUnions,Comp.bind_val',Comp.emit_val,ih,List.map_cons]

@[simp] theorem buildComponentUnions_cost {n : ℕ} (edges : List (Fin n × Fin n)) :
    (buildComponentUnions edges).cost = 3 * edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildComponentUnions,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

structure ComponentRoots {n : ℕ} (edges : List (Fin n × Fin n)) where
  root : Fin n → Fin n
  correct : ∀ u v, root u = root v ↔
    ufEquiv (edges.map (fun p => UFOp.union p.1 p.2)) u v

/-- Retain roots returned by actual union and compressed-find operations. -/
def buildComponentRoots {n : ℕ} (edges : List (Fin n × Fin n)) : Comp (ComponentRoots edges) :=
  let opRun := buildComponentUnions edges
  let ops : {xs : List (UFOp n) // xs = edges.map (fun p => UFOp.union p.1 p.2)} :=
    ⟨opRun.val,buildComponentUnions_val edges⟩
  Comp.bind (⟨ops,opRun.trace⟩ : Comp {xs : List (UFOp n) // xs = edges.map (fun p => UFOp.union p.1 p.2)}) fun ops =>
    let unionRun := ufRunOps n ops.val
    let unionSpec := ufRunOps_correct n ops.val
    let state : {s : UFState n // UFInv s ∧ ∀ u v, rootOf s u = rootOf s v ↔
        ufEquiv (edges.map (fun p => UFOp.union p.1 p.2)) u v} :=
      ⟨unionRun.val.1,unionSpec.1,by
        intro u v
        exact (unionSpec.2 u v).trans (by rw [ops.property])⟩
    Comp.bind (⟨state,unionRun.trace⟩ : Comp {s : UFState n // UFInv s ∧ ∀ u v, rootOf s u = rootOf s v ↔
        ufEquiv (edges.map (fun p => UFOp.union p.1 p.2)) u v}) fun state =>
      let findRun := findComponentRoots state.val (List.finRange n)
      let findSpec := findComponentRoots_spec (List.finRange n) state.val state.property.1
      {val := {
        root := findRun.val.2
        correct := by
          intro u v
          rw [findSpec.2.2 u (List.mem_finRange u),findSpec.2.2 v (List.mem_finRange v)]
          exact state.property.2 u v
      },trace := findRun.trace}

theorem buildComponentRoots_cost {n : ℕ} (hn : 1 ≤ n) (edges : List (Fin n × Fin n)) :
    ((buildComponentRoots edges).cost : ℝ) ≤
      100 * ((edges.length : ℝ) + (n : ℝ) * tau n) := by
  let ops := (buildComponentUnions edges).val
  let state := (ufRunOps n ops).val.1
  have hu := ufRunOps_cost_nat_le n hn ops
  have hinv := (ufRunOps_correct n ops).1
  have hf := findComponentRoots_amortized hn (List.finRange n) state hinv
  have hlast := (findComponentRoots_spec (List.finRange n) state hinv).1
  have hp := ufPotential_le hlast hn
  have hops : ops.length = edges.length := by simp [ops]
  simp only [List.length_finRange] at hf
  rw [hops] at hu
  have hnat : (buildComponentRoots edges).cost ≤ 33 * edges.length + 6 * n * ufB1 n + 27 * n := by
    unfold buildComponentRoots
    rw [Comp.bind_cost',Comp.bind_cost']
    change (buildComponentUnions edges).cost + ((ufRunOps n ops).cost +
      (findComponentRoots state (List.finRange n)).cost) ≤ _
    rw [buildComponentUnions_cost]
    nlinarith [Nat.zero_le (ufPotential state)]
  have hreal : ((buildComponentRoots edges).cost : ℝ) ≤
      33 * (edges.length : ℝ) + 6 * (n : ℝ) * (ufB1 n : ℝ) + 27 * (n : ℝ) := by
    exact_mod_cast hnat
  have hb := ufB1_le_ten_tau n
  have ht := tau_ge_two n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ edges.length := Nat.cast_nonneg _
  nlinarith


structure ComponentLabels {n : ℕ} (edges : List (Fin n × Fin n)) where
  representative : Fin n → Fin n
  related : ∀ v, ufEquiv (edges.map (fun p => UFOp.union p.1 p.2)) v (representative v)
  least : ∀ v w, ufEquiv (edges.map (fun p => UFOp.union p.1 p.2)) v w → representative v ≤ w

/-- Compute canonical minimum representatives by bucketing actual UF roots. -/
def buildComponentLabels {n : ℕ} (edges : List (Fin n × Fin n)) : Comp (ComponentLabels edges) :=
  Comp.bind (buildComponentRoots edges) fun roots =>
    let minRun := scanComponentMinima roots.root (List.finRange n)
    let out := scatterComponentMinima roots.root minRun.val (List.finRange n)
    have hout : ∀ v m, componentMinimumSpec roots.root (List.finRange n) (roots.root v) = some m →
        out.val v = m := by
      intro v m hm
      dsimp only [out]
      rw [scatterComponentMinima_val]
      simp only [List.mem_finRange,↓reduceIte]
      rw [scanComponentMinima_val,hm]
      rfl
    {val := {
      representative := out.val
      related := by
        intro v
        obtain ⟨m,hm,_⟩ := componentMinimumSpec_bound roots.root (List.finRange n)
          (roots.root v) v (List.mem_finRange v) rfl
        rw [hout v m hm]
        exact (roots.correct v m).mp (componentMinimumSpec_mem roots.root _ _ _ hm).2.symm
      least := by
        intro v w hrel
        have hr := (roots.correct v w).mpr hrel
        obtain ⟨m,hm,hbound⟩ := componentMinimumSpec_bound roots.root (List.finRange n)
          (roots.root v) w (List.mem_finRange w) hr.symm
        rw [hout v m hm]
        exact hbound
    },trace := minRun.trace ++ out.trace}

theorem buildComponentLabels_cost {n : ℕ} (hn : 1 ≤ n) (edges : List (Fin n × Fin n)) :
    ((buildComponentLabels edges).cost : ℝ) ≤
      110 * ((edges.length : ℝ) + (n : ℝ) * tau n) := by
  have hu := buildComponentRoots_cost hn edges
  let roots := (buildComponentRoots edges).val
  have hm := scanComponentMinima_cost roots.root (List.finRange n)
  have hs := scatterComponentMinima_cost roots.root
    (scanComponentMinima roots.root (List.finRange n)).val (List.finRange n)
  simp only [List.length_finRange] at hm hs
  have htrace : (buildComponentLabels edges).cost = (buildComponentRoots edges).cost +
      ((scanComponentMinima roots.root (List.finRange n)).cost +
      (scatterComponentMinima roots.root (scanComponentMinima roots.root (List.finRange n)).val
        (List.finRange n)).cost) := by
    unfold buildComponentLabels
    rw [Comp.bind_cost']
    simp only [Comp.cost,List.length_append,roots]
  rw [htrace,Nat.cast_add,Nat.cast_add]
  have hmR : ((scanComponentMinima roots.root (List.finRange n)).cost : ℝ) ≤ 5 * (n : ℝ) := by
    have h : (scanComponentMinima roots.root (List.finRange n)).cost ≤ 5 * n := by omega
    exact_mod_cast h
  have hsR : ((scatterComponentMinima roots.root
      (scanComponentMinima roots.root (List.finRange n)).val (List.finRange n)).cost : ℝ) = 4 * (n : ℝ) := by
    have h : (scatterComponentMinima roots.root
      (scanComponentMinima roots.root (List.finRange n)).val (List.finRange n)).cost = 4 * n := by omega
    exact_mod_cast h
  have ht := tau_ge_two n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ edges.length := Nat.cast_nonneg _
  nlinarith

namespace ComponentLabels
variable {n : ℕ} {edges : List (Fin n × Fin n)} (labels : ComponentLabels edges)

theorem same_iff (v w : Fin n) : labels.representative v = labels.representative w ↔
    ufEquiv (edges.map (fun p => UFOp.union p.1 p.2)) v w := by
  constructor
  · intro h
    have hv := labels.related v
    have hw := labels.related w
    rw [← h] at hw
    exact Relation.EqvGen.trans _ _ _ hv (Relation.EqvGen.symm _ _ hw)
  · intro h
    apply le_antisymm
    · exact labels.least v _ (Relation.EqvGen.trans _ _ _ h (labels.related w))
    · exact labels.least w _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) (labels.related v))

theorem idempotent (v : Fin n) : labels.representative (labels.representative v) = labels.representative v :=
  ((labels.same_iff v (labels.representative v)).mpr (labels.related v)).symm
end ComponentLabels

def emitComponentRepresentative {n : ℕ} (keep : Bool) (v : Fin n) (tail : List (Fin n)) : Comp (List (Fin n)) :=
  if keep then Comp.emit .arrayWrite (v :: tail) else Comp.pure tail

@[simp] theorem emitComponentRepresentative_val {n : ℕ} (keep : Bool) (v : Fin n) (tail : List (Fin n)) :
    (emitComponentRepresentative keep v tail).val = if keep then v :: tail else tail := by
  cases keep <;> rfl

theorem emitComponentRepresentative_cost {n : ℕ} (keep : Bool) (v : Fin n) (tail : List (Fin n)) :
    (emitComponentRepresentative keep v tail).cost ≤ 1 := by
  cases keep <;> simp [emitComponentRepresentative]

def testComponentRepresentative {n : ℕ} (labels : Fin n → Fin n) (v : Fin n) : Comp Bool :=
  Comp.bind (Comp.emit .arrayRead (labels v)) fun r =>
    Comp.emit .wordCmp (decide (r = v))

@[simp] theorem testComponentRepresentative_val {n : ℕ} (labels : Fin n → Fin n) (v : Fin n) :
    (testComponentRepresentative labels v).val = decide (labels v = v) := rfl

@[simp] theorem testComponentRepresentative_cost {n : ℕ} (labels : Fin n → Fin n) (v : Fin n) :
    (testComponentRepresentative labels v).cost = 2 := rfl

/-- List representatives by scanning the returned array, not by forming all
pairs of connected vertices. -/
def collectComponentRepresentatives {n : ℕ} (labels : Fin n → Fin n) :
    List (Fin n) → Comp (List (Fin n))
  | [] => Comp.pure []
  | v :: rest =>
      Comp.bind (testComponentRepresentative labels v) fun keep =>
      Comp.bind (collectComponentRepresentatives labels rest) fun tail =>
        emitComponentRepresentative keep v tail

@[simp] theorem collectComponentRepresentatives_val {n : ℕ} (labels : Fin n → Fin n)
    (vs : List (Fin n)) :
    (collectComponentRepresentatives labels vs).val = vs.filter (fun v => decide (labels v = v)) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [collectComponentRepresentatives,Comp.bind_val',Comp.emit_val,ih,List.filter_cons,emitComponentRepresentative_val,testComponentRepresentative_val]

theorem collectComponentRepresentatives_cost {n : ℕ} (labels : Fin n → Fin n)
    (vs : List (Fin n)) : (collectComponentRepresentatives labels vs).cost ≤ 3 * vs.length := by
  induction vs with
  | nil => simp [collectComponentRepresentatives]
  | cons v rest ih =>
    have hc := emitComponentRepresentative_cost (testComponentRepresentative labels v).val v
      (collectComponentRepresentatives labels rest).val
    simp only [collectComponentRepresentatives,Comp.bind_cost',testComponentRepresentative_cost,List.length_cons]
    omega

end SSSP.Primitives
