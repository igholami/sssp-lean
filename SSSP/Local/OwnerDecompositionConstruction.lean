import SSSP.Outer.TreeRooting
import SSSP.Outer.TreeNetworkConstruction

/-! Actual cached postorder separator marking for owner decomposition. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

structure SeparatorState (n : ℕ) where
  returned : Fin n → ℕ
  total : Fin n → ℕ
  marked : Fin n → Bool

noncomputable def sumChildReturns {n : ℕ} (returned : Fin n → ℕ) : List (Fin n) → Comp ℕ
  | [] => Comp.pure 1
  | c :: cs => Comp.bind (sumChildReturns returned cs) fun total =>
      Comp.bind (Comp.emit .arrayRead (returned c)) fun key =>
        Comp.emit .wordAdd (total + key)

@[simp] theorem sumChildReturns_val {n : ℕ} (returned : Fin n → ℕ) (cs : List (Fin n)) :
    (sumChildReturns returned cs).val = 1 + (cs.map returned).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumChildReturns, Comp.bind_val', Comp.emit_val, ih, List.map_cons, List.sum_cons]
    omega

@[simp] theorem sumChildReturns_cost {n : ℕ} (returned : Fin n → ℕ) (cs : List (Fin n)) :
    (sumChildReturns returned cs).cost = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [sumChildReturns, Comp.bind_cost', Comp.emit_cost, ih, List.length_cons]
    omega

noncomputable def separatorStep {n : ℕ} (children : Fin n → List (Fin n)) (b : ℕ)
    (v : Fin n) (st : SeparatorState n) : Comp (SeparatorState n) :=
  Comp.bind (Comp.emit .arrayRead (children v)) fun cs =>
    Comp.bind (sumChildReturns st.returned cs) fun total =>
      Comp.bind (Comp.emit .wordCmp (decide (b ≤ total))) fun mark =>
        Comp.bind (Comp.emit .branch mark) fun marked =>
          Comp.emitN .arrayWrite 3
            { returned := Function.update st.returned v (if marked then 0 else total)
              total := Function.update st.total v total
              marked := Function.update st.marked v marked }

@[simp] theorem separatorStep_val {n : ℕ} (children : Fin n → List (Fin n)) (b : ℕ)
    (v : Fin n) (st : SeparatorState n) :
    (separatorStep children b v st).val =
      { returned := Function.update st.returned v
          (if b ≤ 1 + ((children v).map st.returned).sum then 0 else 1 + ((children v).map st.returned).sum)
        total := Function.update st.total v (1 + ((children v).map st.returned).sum)
        marked := Function.update st.marked v (decide (b ≤ 1 + ((children v).map st.returned).sum)) } := by
  simp only [separatorStep, Comp.bind_val', Comp.emit_val, Comp.emitN_val, sumChildReturns_val]
  by_cases h : b ≤ 1 + ((children v).map st.returned).sum <;> simp [h]

@[simp] theorem separatorStep_cost {n : ℕ} (children : Fin n → List (Fin n)) (b : ℕ)
    (v : Fin n) (st : SeparatorState n) :
    (separatorStep children b v st).cost = 6 + 2 * (children v).length := by
  simp only [separatorStep, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, Comp.emitN_cost,
    sumChildReturns_cost]
  omega

theorem separatorStep_correct {n : ℕ} (F : RootedTree n) (children : Fin n → List (Fin n))
    (hchildren : ∀ v, children v = F.children v) (b : ℕ) (v : Fin n) (st : SeparatorState n)
    (hc : ∀ c ∈ children v, st.returned c = F.resReturn b c) :
    (separatorStep children b v st).val.returned v = F.resReturn b v ∧
    (separatorStep children b v st).val.total v = F.resSum b v ∧
    (separatorStep children b v st).val.marked v = F.isPostMark b v := by
  have hs : 1 + ((children v).map st.returned).sum = F.resSum b v := by
    rw [show (children v).map st.returned = (children v).map (F.resReturn b) from
      List.map_congr_left hc, hchildren v]
    exact (F.resSum_eq b v).symm
  simp only [separatorStep_val, Function.update_self, hs, RootedTree.resReturn, RootedTree.isPostMark]
  simp

theorem separatorStep_outside {n : ℕ} (children : Fin n → List (Fin n)) (b : ℕ)
    (v z : Fin n) (st : SeparatorState n) (hz : z ≠ v) :
    (separatorStep children b v st).val.returned z = st.returned z ∧
    (separatorStep children b v st).val.total z = st.total z ∧
    (separatorStep children b v st).val.marked z = st.marked z := by
  simp only [separatorStep_val, Function.update_of_ne hz]
  simp

noncomputable def separatorLoop {n : ℕ} (children : Fin n → List (Fin n)) (b : ℕ) :
    List (Fin n) → SeparatorState n → Comp (SeparatorState n)
  | [], st => Comp.pure st
  | v :: vs, st => Comp.bind (separatorStep children b v st) fun st' => separatorLoop children b vs st'

def SeparatorInv {n : ℕ} (F : RootedTree n) (b : ℕ) (remaining : List (Fin n))
    (st : SeparatorState n) : Prop :=
  ∀ v, v ∉ remaining → st.returned v = F.resReturn b v ∧ st.total v = F.resSum b v ∧
    st.marked v = F.isPostMark b v

theorem separatorLoop_correct {n : ℕ} (F : RootedTree n) (children : Fin n → List (Fin n))
    (hchildren : ∀ v, children v = F.children v) (b : ℕ) (rank : Fin n → ℕ)
    (harc : ∀ c v, F.parent c = some v → rank c < rank v)
    (vs : List (Fin n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
    (st : SeparatorState n) (hi : SeparatorInv F b vs st) :
    SeparatorInv F b [] (separatorLoop children b vs st).val := by
  induction vs generalizing st with
  | nil => exact hi
  | cons v vs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    have hc : ∀ c ∈ children v, st.returned c = F.resReturn b c := by
      intro c hcv
      have hp := (F.mem_children_iff v c).mp (hchildren v ▸ hcv)
      have hlt := harc c v hp
      have hn : c ∉ v :: vs := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · omega
        · have hh := hhead c hmem
          omega
      exact (hi c hn).1
    have hstep := separatorStep_correct F children hchildren b v st hc
    simp only [separatorLoop, Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases hzv : z = v
    · subst z
      exact hstep
    · have hold := hi z (by simpa only [List.mem_cons, not_or] using And.intro hzv hz)
      obtain ⟨hr,ht,hm⟩ := separatorStep_outside children b v z st hzv
      exact ⟨hr.trans hold.1,ht.trans hold.2.1,hm.trans hold.2.2⟩

theorem separatorLoop_cost {n : ℕ} (children : Fin n → List (Fin n)) (b : ℕ)
    (vs : List (Fin n)) (st : SeparatorState n) :
    (separatorLoop children b vs st).cost = 6 * vs.length +
      2 * (vs.map fun v => (children v).length).sum := by
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih =>
    simp only [separatorLoop, Comp.bind_cost', separatorStep_cost, ih, List.length_cons,
      List.map_cons, List.sum_cons]
    omega

noncomputable def projectChildren {n : ℕ} : List (Fin n × ℝ) → Comp (List (Fin n))
  | [] => Comp.pure []
  | p :: ps => Comp.bind (projectChildren ps) fun tail =>
      Comp.bind (Comp.emit .arrayRead p.1) fun child => Comp.emit .arrayWrite (child :: tail)

@[simp] theorem projectChildren_val {n : ℕ} (ps : List (Fin n × ℝ)) :
    (projectChildren ps).val = ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [projectChildren, Comp.bind_val', Comp.emit_val, ih, List.map_cons]

@[simp] theorem projectChildren_cost {n : ℕ} (ps : List (Fin n × ℝ)) :
    (projectChildren ps).cost = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [projectChildren, Comp.bind_cost', Comp.emit_cost, ih, List.length_cons]
    omega

noncomputable def buildChildArrays {n : ℕ} (adj : Fin n → List (Fin n × ℝ)) :
    List (Fin n) → Comp (Fin n → List (Fin n))
  | [] => Comp.emitN .arrayWrite n (fun _ => [])
  | v :: vs => Comp.bind (buildChildArrays adj vs) fun children =>
      Comp.bind (Comp.emit .arrayRead (adj v)) fun edges =>
        Comp.bind (projectChildren edges) fun cs =>
          Comp.emit .arrayWrite (Function.update children v cs)

theorem buildChildArrays_val {n : ℕ} (adj : Fin n → List (Fin n × ℝ)) (vs : List (Fin n)) (v : Fin n) :
    (buildChildArrays adj vs).val v = if v ∈ vs then (adj v).map Prod.fst else [] := by
  classical
  induction vs with
  | nil => simp [buildChildArrays]
  | cons u us ih =>
    simp only [buildChildArrays, Comp.bind_val', Comp.emit_val, projectChildren_val]
    by_cases hv : v = u
    · subst v; simp
    · simp [Function.update_of_ne hv, ih, hv]

theorem buildChildArrays_cost {n : ℕ} (adj : Fin n → List (Fin n × ℝ)) (vs : List (Fin n)) :
    (buildChildArrays adj vs).cost = n + 2 * vs.length + 2 * (vs.map fun v => (adj v).length).sum := by
  induction vs with
  | nil => simp [buildChildArrays]
  | cons v vs ih =>
    simp only [buildChildArrays, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
      projectChildren_cost, ih, List.length_cons, List.map_cons, List.sum_cons]
    omega

noncomputable def initSeparatorState (n : ℕ) : Comp (SeparatorState n) :=
  Comp.emitN .arrayWrite (3 * n) { returned := fun _ => 0, total := fun _ => 0, marked := fun _ => false }

noncomputable def buildSeparatorMarks {n : ℕ} (F : RootedTree n) (b : ℕ) : Comp (SeparatorState n) :=
  Comp.bind (buildRootedBottleneckNetwork F (fun _ => 0) (fun _ => le_refl 0)) fun network =>
    Comp.bind (buildChildArrays network.downAdj (List.finRange n)) fun children =>
      Comp.bind (topoSortDAG (weightedUnderlying (network.directionGraph true))
        (network.directionGraph_isDAG true)) fun order =>
          Comp.bind (initSeparatorState n) fun initial =>
            separatorLoop children b order initial

theorem buildSeparatorMarks_correct {n : ℕ} (F : RootedTree n) (b : ℕ) :
    ∀ v, (buildSeparatorMarks F b).val.returned v = F.resReturn b v ∧
      (buildSeparatorMarks F b).val.total v = F.resSum b v ∧
      (buildSeparatorMarks F b).val.marked v = F.isPostMark b v := by
  let network := (buildRootedBottleneckNetwork F (fun _ => 0) (fun _ => le_refl 0)).val
  let children := (buildChildArrays network.downAdj (List.finRange n)).val
  let order := (topoSortDAG (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)).val
  have hdown : network.downAdj = childAdjSpec F (fun _ => 0) (List.finRange n) := by
    change (buildTreeAdjLists F (fun _ => 0) (List.finRange n)).val.2 = _
    exact congrArg Prod.snd (buildTreeAdjLists_val F (fun _ => 0) (List.finRange n))
  have hchildren : ∀ v, children v = F.children v := by
    intro v
    change (buildChildArrays network.downAdj (List.finRange n)).val v = _
    rw [buildChildArrays_val]
    simp only [List.mem_finRange, ↓reduceIte, hdown]
    simp [childAdjSpec, RootedTree.children, List.map_map, Function.comp_def]
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange n)
  have hsort : order.Pairwise fun u v => order.idxOf u < order.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj] using hij
  have hcover : ∀ v, v ∈ order := fun v => hperm.mem_iff.mpr (List.mem_finRange v)
  have harc : ∀ c v, F.parent c = some v → order.idxOf c < order.idxOf v := by
    intro c v hp
    apply htop c v
    exact List.mem_map.mpr ⟨(v,0),(network.up_mem c v 0).mpr ⟨hp,rfl⟩,rfl⟩
  have hi : SeparatorInv F b order (initSeparatorState n).val := by
    intro v hv
    exact False.elim (hv (hcover v))
  have hf := separatorLoop_correct F children hchildren b (fun v => order.idxOf v)
    harc order hsort (initSeparatorState n).val hi
  intro v
  exact hf v (by simp)

theorem buildSeparatorMarks_cost {n : ℕ} (F : RootedTree n) (b : ℕ) :
    (buildSeparatorMarks F b).cost ≤ 40 * n + 1 := by
  classical
  let prepared := buildRootedBottleneckNetwork F (fun _ => 0) (fun _ => le_refl 0)
  let network := prepared.val
  let childComp := buildChildArrays network.downAdj (List.finRange n)
  let children := childComp.val
  let sorted := topoSortDAG (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  let order := sorted.val
  let initial := initSeparatorState n
  have hp : prepared.cost ≤ 8 * n := buildRootedBottleneckNetwork_cost F (fun _ => 0) _
  have hchild : childComp.cost ≤ 5 * n := by
    have hc := buildChildArrays_cost network.downAdj (List.finRange n)
    have hs : ((List.finRange n).map fun v => (network.downAdj v).length).sum ≤ n := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
      exact network.down_size
    simp only [List.length_finRange] at hc
    change childComp.cost = _ at hc
    omega
  obtain ⟨hperm,_⟩ := topoSortDAG_correct (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  have hlen : order.length = n := by simpa only [List.length_finRange] using hperm.length_eq
  have hsChildren : (∑ v : Fin n, (children v).length) ≤ n := by
    calc
      _ = ∑ v : Fin n, (network.downAdj v).length := by
        apply Finset.sum_congr rfl
        intro v _
        change ((buildChildArrays network.downAdj (List.finRange n)).val v).length = _
        rw [buildChildArrays_val]
        simp only [List.mem_finRange, ↓reduceIte, List.length_map]
      _ ≤ n := network.down_size
  have hsum : (order.map fun v => (children v).length).sum ≤ n := by
    have hh : (order.map fun v => (children v).length).sum = ∑ v : Fin n, (children v).length := by
      rw [← List.sum_ofFn, List.ofFn_eq_map]
      exact (hperm.map (fun v => (children v).length)).sum_eq
    rw [hh]
    exact hsChildren
  have hloop : (separatorLoop children b order initial.val).cost ≤ 8 * n := by
    rw [separatorLoop_cost, hlen]
    omega
  have hsort := topoSortDAG_cost_le (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  change sorted.cost ≤ 6 * n + 8 * n + 1 at hsort
  have hinit : initial.cost = 3 * n := by simp [initial,initSeparatorState]
  unfold buildSeparatorMarks
  simp only [Comp.bind_cost']
  change prepared.cost + (childComp.cost + (sorted.cost + (initial.cost + (separatorLoop children b order initial.val).cost))) ≤ _
  omega

noncomputable def buildOwnerSeparator (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) :
    Comp (SeparatorState G.n) :=
  Comp.bind (buildRootedTree T G.defaultRoot) fun F => buildSeparatorMarks F b

theorem buildOwnerSeparator_correct (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) :
    ∀ v, (buildOwnerSeparator G T b).val.returned v = (rootedOfTree T G.defaultRoot).resReturn b v ∧
      (buildOwnerSeparator G T b).val.total v = (rootedOfTree T G.defaultRoot).resSum b v ∧
      (buildOwnerSeparator G T b).val.marked v = (rootedOfTree T G.defaultRoot).isPostMark b v := by
  unfold buildOwnerSeparator
  simp only [Comp.bind_val', buildRootedTree_val]
  exact buildSeparatorMarks_correct _ b

theorem buildOwnerSeparator_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) :
    (buildOwnerSeparator G T b).cost ≤ 79 * G.n + 3 := by
  have hr := buildRootedTree_cost T G.defaultRoot
  have hs := buildSeparatorMarks_cost (buildRootedTree T G.defaultRoot).val b
  unfold buildOwnerSeparator
  simp only [Comp.bind_cost']
  omega

noncomputable def collectSeparatorMarks {n : ℕ} (marked : Fin n → Bool) :
    List (Fin n) → Comp (List (Fin n))
  | [] => Comp.pure []
  | v :: vs => Comp.bind (Comp.emit .arrayRead (marked v)) fun isMarked =>
      Comp.bind (Comp.emit .branch isMarked) fun keep =>
        Comp.bind (collectSeparatorMarks marked vs) fun tail =>
          if keep then Comp.emit .arrayWrite (v :: tail) else Comp.pure tail

@[simp] theorem collectSeparatorMarks_val {n : ℕ} (marked : Fin n → Bool) (vs : List (Fin n)) :
    (collectSeparatorMarks marked vs).val = vs.filter marked := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [collectSeparatorMarks, Comp.bind_val', Comp.emit_val]
    cases h : marked v <;> simp [h,ih]

theorem collectSeparatorMarks_cost {n : ℕ} (marked : Fin n → Bool) (vs : List (Fin n)) :
    (collectSeparatorMarks marked vs).cost ≤ 3 * vs.length := by
  induction vs with
  | nil => simp [collectSeparatorMarks]
  | cons v vs ih =>
    simp only [collectSeparatorMarks, Comp.bind_cost', Comp.emit_cost, Comp.emit_val, List.length_cons]
    cases marked v <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.emit_cost, Comp.pure_cost] <;> omega

noncomputable def chooseSeparatorFallback {n : ℕ} (root : Fin n) (marks : List (Fin n)) : Comp (List (Fin n)) :=
  Comp.bind (Comp.emit .wordCmp (decide (marks = []))) fun empty =>
    Comp.bind (Comp.emit .branch empty) fun useRoot =>
      if useRoot then Comp.emit .arrayWrite [root] else Comp.pure marks

@[simp] theorem chooseSeparatorFallback_val {n : ℕ} (root : Fin n) (marks : List (Fin n)) :
    (chooseSeparatorFallback root marks).val = if marks = [] then [root] else marks := by
  simp only [chooseSeparatorFallback, Comp.bind_val', Comp.emit_val]
  by_cases h : marks = [] <;> simp [h]

theorem chooseSeparatorFallback_cost {n : ℕ} (root : Fin n) (marks : List (Fin n)) :
    (chooseSeparatorFallback root marks).cost ≤ 3 := by
  simp only [chooseSeparatorFallback, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
  by_cases h : marks = [] <;> simp [h,Comp.emit_cost,Comp.pure_cost]

noncomputable def buildInitialSeparator (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) :
    Comp { marks : List (Fin G.n) // marks.toFinset = markSetA0 G T b } := by
  classical
  let marking := buildOwnerSeparator G T b
  let raw := collectSeparatorMarks marking.val.marked (List.finRange G.n)
  let selected := chooseSeparatorFallback G.defaultRoot raw.val
  have hm : marking.val.marked = (rootedOfTree T G.defaultRoot).isPostMark b := by
    funext v
    exact (buildOwnerSeparator_correct G T b v).2.2
  have hraw : raw.val.toFinset = rawMarks G T b := by
    dsimp only [raw]
    rw [collectSeparatorMarks_val,hm]
    ext v
    simp [rawMarks]
  have hselected : selected.val.toFinset = markSetA0 G T b := by
    dsimp only [selected]
    rw [chooseSeparatorFallback_val]
    by_cases hn : raw.val = []
    · have hempty : rawMarks G T b = ∅ := by rw [← hraw,hn]; rfl
      simp [hn,markSetA0,hempty]
    · have hne : (rawMarks G T b).Nonempty := by
        rw [← hraw]
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        have hh : raw.val = [] := by simpa using he
        exact hn hh
      simp [hn,markSetA0,hne,hraw]
  exact { val := ⟨selected.val,hselected⟩
          trace := marking.trace ++ raw.trace ++ selected.trace }

theorem buildInitialSeparator_cost (G : PosGraph) (T : SpanningTree G.toMultigraph) (b : ℕ) :
    (buildInitialSeparator G T b).cost ≤ 82 * G.n + 6 := by
  let marking := buildOwnerSeparator G T b
  let raw := collectSeparatorMarks marking.val.marked (List.finRange G.n)
  let selected := chooseSeparatorFallback G.defaultRoot raw.val
  have hm := buildOwnerSeparator_cost G T b
  have hr := collectSeparatorMarks_cost marking.val.marked (List.finRange G.n)
  have hs := chooseSeparatorFallback_cost G.defaultRoot raw.val
  simp only [List.length_finRange] at hr
  change (marking.trace ++ raw.trace ++ selected.trace).length ≤ _
  rw [List.length_append,List.length_append]
  change marking.cost + raw.cost + selected.cost ≤ _
  change marking.cost ≤ _ at hm
  change raw.cost ≤ _ at hr
  change selected.cost ≤ _ at hs
  omega

/-- With any marked root, the Steiner subtree is the union of root-to-mark paths.
This permits one cached postorder sweep instead of enumerating pairs of marks. -/
theorem steinerSet_iff_root_mark_path (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (r : Fin G.n)
    (hr : r ∈ markSetA0 G T b) (v : Fin G.n) :
    v ∈ steinerSet G T b ↔
      ∃ a ∈ markSetA0 G T b, v ∈ (treePath T r a).support := by
  classical
  constructor
  · intro hv
    obtain ⟨_,a,ha,c,hc,hv⟩ := Finset.mem_filter.mp hv
    rcases treePath_mem_support_of_append T a r c v hv with h | h
    · exact ⟨a,ha,by rw [← treePath_reverse T a r,walk_support_reverse_mem]; exact h⟩
    · exact ⟨c,hc,h⟩
  · rintro ⟨a,ha,hv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,hr,a,ha,hv⟩

/-- Read each cached child flag once; the returned value is the subtree OR. -/
noncomputable def readChildMarks {n : ℕ} (flags : Fin n → Bool) :
    List (Fin n) → Comp Bool
  | [] => Comp.pure false
  | c :: cs => Comp.bind (readChildMarks flags cs) fun tail =>
      Comp.bind (Comp.emit .arrayRead (flags c)) fun head =>
        Comp.emit .wordCmp (head || tail)

@[simp] theorem readChildMarks_val {n : ℕ} (flags : Fin n → Bool)
    (cs : List (Fin n)) :
    (readChildMarks flags cs).val = true ↔ ∃ c ∈ cs, flags c = true := by
  induction cs with
  | nil => simp [readChildMarks,Comp.pure]
  | cons c cs ih =>
    simp only [readChildMarks,Comp.bind_val',Comp.emit_val,Bool.or_eq_true,ih]
    simp only [List.mem_cons,exists_eq_or_imp]

@[simp] theorem readChildMarks_cost {n : ℕ} (flags : Fin n → Bool)
    (cs : List (Fin n)) : (readChildMarks flags cs).cost = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [readChildMarks,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons]
    omega

noncomputable def steinerFlagStep {n : ℕ} (children : Fin n → List (Fin n))
    (marked flags : Fin n → Bool) (v : Fin n) : Comp (Fin n → Bool) :=
  Comp.bind (Comp.emit .arrayRead (children v)) fun cs =>
    Comp.bind (readChildMarks flags cs) fun descendants =>
      Comp.bind (Comp.emit .arrayRead (marked v)) fun own =>
        Comp.bind (Comp.emit .wordCmp (own || descendants)) fun active =>
          Comp.emit .arrayWrite (Function.update flags v active)

@[simp] theorem steinerFlagStep_at {n : ℕ} (children : Fin n → List (Fin n))
    (marked flags : Fin n → Bool) (v : Fin n) :
    (steinerFlagStep children marked flags v).val v = true ↔
      marked v = true ∨ ∃ c ∈ children v, flags c = true := by
  simp [steinerFlagStep,Comp.bind_val',Comp.emit_val,readChildMarks_val]

@[simp] theorem steinerFlagStep_cost {n : ℕ} (children : Fin n → List (Fin n))
    (marked flags : Fin n → Bool) (v : Fin n) :
    (steinerFlagStep children marked flags v).cost = 4 + 2 * (children v).length := by
  simp only [steinerFlagStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
    readChildMarks_cost]
  omega

noncomputable def steinerFlagLoop {n : ℕ} (children : Fin n → List (Fin n))
    (marked : Fin n → Bool) : List (Fin n) → (Fin n → Bool) → Comp (Fin n → Bool)
  | [], flags => Comp.pure flags
  | v :: vs, flags => Comp.bind (steinerFlagStep children marked flags v) fun next =>
      steinerFlagLoop children marked vs next

/-- The postorder flag sweep realizes any child-OR recurrence. The specification is
only used in the proof; the executable sweep reads cached flags and child arrays. -/
theorem steinerFlagLoop_correct {n : ℕ} (children : Fin n → List (Fin n))
    (marked target : Fin n → Bool)
    (hrec : ∀ v, target v = true ↔ marked v = true ∨
      ∃ c ∈ children v, target c = true)
    (rank : Fin n → ℕ) (harc : ∀ v c, c ∈ children v → rank c < rank v)
    (vs : List (Fin n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
    (flags : Fin n → Bool) (hi : ∀ v, v ∉ vs → flags v = target v) :
    (steinerFlagLoop children marked vs flags).val = target := by
  induction vs generalizing flags with
  | nil => funext v; exact hi v (by simp)
  | cons v vs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
    have hc : ∀ c ∈ children v, flags c = target c := by
      intro c hcv
      apply hi
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · have := harc c c hcv; omega
      · have := harc v c hcv; have := hhead c hmem; omega
    have hv : (steinerFlagStep children marked flags v).val v = target v := by
      apply Bool.eq_iff_iff.mpr
      rw [steinerFlagStep_at,hrec]
      constructor
      · rintro (h | ⟨c,hc',h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c,hc',by rw [← hc c hc']; exact h⟩
      · rintro (h | ⟨c,hc',h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨c,hc',by rw [hc c hc']; exact h⟩
    simp only [steinerFlagLoop,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases hzv : z = v
    · subst z; exact hv
    · have hzold := hi z (by simp [hzv,hz])
      simpa [steinerFlagStep,Comp.bind_val',Comp.emit_val,
        Function.update_of_ne hzv] using hzold

theorem steinerFlagLoop_cost {n : ℕ} (children : Fin n → List (Fin n))
    (marked flags : Fin n → Bool) (vs : List (Fin n)) :
    (steinerFlagLoop children marked vs flags).cost = 4 * vs.length +
      2 * (vs.map fun v => (children v).length).sum := by
  induction vs generalizing flags with
  | nil => rfl
  | cons v vs ih =>
    simp only [steinerFlagLoop,Comp.bind_cost',steinerFlagStep_cost,ih,
      List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem ancestor_child_decomposition {n : ℕ} (F : RootedTree n)
    (v a : Fin n) : F.IsAncestor v a ↔
      v = a ∨ ∃ c ∈ F.children v, F.IsAncestor c a := by
  constructor
  · intro ha
    have hg : ∀ d (a : Fin n), F.depth a = d → F.IsAncestor v a →
        v = a ∨ ∃ c ∈ F.children v, F.IsAncestor c a := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro a hd ha
        by_cases heq : v = a
        · exact Or.inl heq
        cases hp : F.parent a with
        | none =>
          have hzero := F.depth_root a hp
          have hve : F.depth v = F.depth a := by have := ha.1; omega
          exact Or.inl (F.isAncestor_of_eq_depth ha (F.isAncestor_refl a) hve)
        | some p =>
          have hdep := F.depth_parent a p hp
          have hvp := F.isAncestor_of_parent_ne hp ha heq
          rcases ih (F.depth p) (by omega) p rfl hvp with he | ⟨c,hcv,hcp⟩
          · subst p
            exact Or.inr ⟨a,(F.mem_children_iff v a).mpr hp,F.isAncestor_refl a⟩
          · exact Or.inr ⟨c,hcv,F.isAncestor_trans hcp (F.isAncestor_parent hp)⟩
    exact hg (F.depth a) a rfl ha
  · rintro (rfl | ⟨c,hcv,hca⟩)
    · exact F.isAncestor_refl v
    · exact F.isAncestor_trans (F.isAncestor_parent ((F.mem_children_iff v c).mp hcv)) hca

theorem markedDescendant_recurrence {n : ℕ} (F : RootedTree n)
    (marks : Fin n → Bool) (v : Fin n) :
    (∃ a, marks a = true ∧ F.IsAncestor v a) ↔
      marks v = true ∨ ∃ c ∈ F.children v, ∃ a, marks a = true ∧ F.IsAncestor c a := by
  constructor
  · rintro ⟨a,hma,hva⟩
    rcases (ancestor_child_decomposition F v a).mp hva with rfl | ⟨c,hcv,hca⟩
    · exact Or.inl hma
    · exact Or.inr ⟨c,hcv,a,hma,hca⟩
  · rintro (hm | ⟨c,hcv,a,hm,hca⟩)
    · exact ⟨v,hm,F.isAncestor_refl v⟩
    · exact ⟨a,hm,(ancestor_child_decomposition F v a).mpr (Or.inr ⟨c,hcv,hca⟩)⟩

noncomputable def buildMarkedDescendants {n : ℕ} (F : RootedTree n) (marks : Fin n → Bool) : Comp (Fin n → Bool) :=
  Comp.bind (buildRootedBottleneckNetwork F (fun _ => 0) (fun _ => le_refl 0)) fun network =>
    Comp.bind (buildChildArrays network.downAdj (List.finRange n)) fun children =>
      Comp.bind (topoSortDAG (weightedUnderlying (network.directionGraph true))
        (network.directionGraph_isDAG true)) fun order =>
          Comp.bind (Comp.emitN .arrayWrite n (fun _ => false)) fun initial =>
            steinerFlagLoop children marks order initial

theorem buildMarkedDescendants_correct {n : ℕ} (F : RootedTree n) (marks : Fin n → Bool) :
    ∀ v, (buildMarkedDescendants F marks).val v = true ↔
      ∃ a, marks a = true ∧ F.IsAncestor v a := by
  let network := (buildRootedBottleneckNetwork F (fun _ => 0) (fun _ => le_refl 0)).val
  let children := (buildChildArrays network.downAdj (List.finRange n)).val
  let order := (topoSortDAG (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)).val
  have hdown : network.downAdj = childAdjSpec F (fun _ => 0) (List.finRange n) := by
    change (buildTreeAdjLists F (fun _ => 0) (List.finRange n)).val.2 = _
    exact congrArg Prod.snd (buildTreeAdjLists_val F (fun _ => 0) (List.finRange n))
  have hchildren : ∀ v, children v = F.children v := by
    intro v
    change (buildChildArrays network.downAdj (List.finRange n)).val v = _
    rw [buildChildArrays_val]
    simp only [List.mem_finRange, ↓reduceIte, hdown]
    simp [childAdjSpec, RootedTree.children, List.map_map, Function.comp_def]
  obtain ⟨hperm,htop⟩ := topoSortDAG_correct (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  have hnd : order.Nodup := hperm.symm.nodup (List.nodup_finRange n)
  have hsort : order.Pairwise fun u v => order.idxOf u < order.idxOf v := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj] using hij
  have hcover : ∀ v, v ∈ order := fun v => hperm.mem_iff.mpr (List.mem_finRange v)
  have harc : ∀ c v, F.parent c = some v → order.idxOf c < order.idxOf v := by
    intro c v hp
    apply htop c v
    exact List.mem_map.mpr ⟨(v,0),(network.up_mem c v 0).mpr ⟨hp,rfl⟩,rfl⟩
  let target := fun v => decide (∃ a, marks a = true ∧ F.IsAncestor v a)
  have hrec : ∀ v, target v = true ↔ marks v = true ∨
      ∃ c ∈ children v, target c = true := by
    intro v
    simp only [target,decide_eq_true_eq,hchildren]
    exact markedDescendant_recurrence F marks v
  have hf := steinerFlagLoop_correct children marks target hrec
    (fun v => order.idxOf v) (fun v c h => harc c v ((F.mem_children_iff v c).mp (hchildren v ▸ h)))
    order hsort (fun _ => false) (fun v hv => False.elim (hv (hcover v)))
  intro v
  change (steinerFlagLoop children marks order (fun _ => false)).val v = true ↔ _
  rw [hf]
  simp only [target,decide_eq_true_eq]

theorem buildMarkedDescendants_cost {n : ℕ} (F : RootedTree n) (marks : Fin n → Bool) :
    (buildMarkedDescendants F marks).cost ≤ 36 * n + 1 := by
  classical
  let prepared := buildRootedBottleneckNetwork F (fun _ => 0) (fun _ => le_refl 0)
  let network := prepared.val
  let childComp := buildChildArrays network.downAdj (List.finRange n)
  let children := childComp.val
  let sorted := topoSortDAG (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  let order := sorted.val
  let initial : Comp (Fin n → Bool) := Comp.emitN .arrayWrite n (fun _ => false)
  have hp : prepared.cost ≤ 8 * n := buildRootedBottleneckNetwork_cost F (fun _ => 0) _
  have hchild : childComp.cost ≤ 5 * n := by
    have hc := buildChildArrays_cost network.downAdj (List.finRange n)
    have hs : ((List.finRange n).map fun v => (network.downAdj v).length).sum ≤ n := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
      exact network.down_size
    simp only [List.length_finRange] at hc
    change childComp.cost = _ at hc
    omega
  obtain ⟨hperm,_⟩ := topoSortDAG_correct (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  have hlen : order.length = n := by simpa only [List.length_finRange] using hperm.length_eq
  have hsChildren : (∑ v : Fin n, (children v).length) ≤ n := by
    calc
      _ = ∑ v : Fin n, (network.downAdj v).length := by
        apply Finset.sum_congr rfl
        intro v _
        change ((buildChildArrays network.downAdj (List.finRange n)).val v).length = _
        rw [buildChildArrays_val]
        simp only [List.mem_finRange, ↓reduceIte, List.length_map]
      _ ≤ n := network.down_size
  have hsum : (order.map fun v => (children v).length).sum ≤ n := by
    have hh : (order.map fun v => (children v).length).sum = ∑ v : Fin n, (children v).length := by
      rw [← List.sum_ofFn, List.ofFn_eq_map]
      exact (hperm.map (fun v => (children v).length)).sum_eq
    rw [hh]
    exact hsChildren
  have hloop : (steinerFlagLoop children marks order initial.val).cost ≤ 6 * n := by
    rw [steinerFlagLoop_cost, hlen]
    omega
  have hsort := topoSortDAG_cost_le (weightedUnderlying (network.directionGraph true)) (network.directionGraph_isDAG true)
  change sorted.cost ≤ 6 * n + 8 * n + 1 at hsort
  have hinit : initial.cost = n := by simp [initial]
  unfold buildMarkedDescendants
  simp only [Comp.bind_cost']
  change prepared.cost + (childComp.cost + (sorted.cost + (initial.cost + (steinerFlagLoop children marks order initial.val).cost))) ≤ _
  omega

theorem rootedOfTree_ancestor_iff_root_path (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (r v a : Fin G.n) :
    (rootedOfTree T r).IsAncestor v a ↔ v ∈ (treePath T r a).support := by
  constructor
  · intro h
    exact rootedOfTree_mem_treePath_of_isAncestor T r r a
      (rootedOfTree_isAncestor_root T r a) v (rootedOfTree_isAncestor_root T r v) h
  · intro h
    have hg : ∀ d (a : Fin G.n), (rootedOfTree T r).depth a = d →
        ∀ v ∈ (treePath T a r).support, (rootedOfTree T r).IsAncestor v a := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro a hd v hv
        cases hp : (rootedOfTree T r).parent a with
        | none =>
          have har : a = r := (treeParent_eq_none_iff T r a).mp hp
          subst a
          rw [treePath_self] at hv
          have hvr : v = r := by simpa [Multigraph.Walk.support] using hv
          subst v
          exact (rootedOfTree T r).isAncestor_refl r
        | some p =>
          obtain ⟨e,he,hs,_,_,hpath⟩ := treeParent_some_spec T r a p hp
          rw [hpath] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact (rootedOfTree T r).isAncestor_refl v
          · have hdep := (rootedOfTree T r).depth_parent a p hp
            exact (rootedOfTree T r).isAncestor_trans
              (ih _ (by omega) p rfl v hv) ((rootedOfTree T r).isAncestor_parent hp)
    apply hg _ a rfl v
    rw [← treePath_reverse T r a,walk_support_reverse_mem]
    exact h

theorem buildMarkedDescendants_steiner (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) (r : Fin G.n)
    (hr : r ∈ markSetA0 G T b) :
    ∀ v, (buildMarkedDescendants (rootedOfTree T r)
      (fun a => decide (a ∈ markSetA0 G T b))).val v = true ↔
        v ∈ steinerSet G T b := by
  intro v
  rw [buildMarkedDescendants_correct,steinerSet_iff_root_mark_path G T b r hr]
  simp only [decide_eq_true_eq,rootedOfTree_ancestor_iff_root_path G T r]

noncomputable def buildMembershipFlags {n : ℕ} : List (Fin n) → Comp (Fin n → Bool)
  | [] => Comp.emitN .arrayWrite n (fun _ => false)
  | v :: vs => Comp.bind (buildMembershipFlags vs) fun flags =>
      Comp.emit .arrayWrite (Function.update flags v true)

@[simp] theorem buildMembershipFlags_val {n : ℕ} (vs : List (Fin n)) :
    (buildMembershipFlags vs).val = fun v => decide (v ∈ vs) := by
  induction vs with
  | nil => funext v; simp [buildMembershipFlags]
  | cons v vs ih =>
    funext z
    simp only [buildMembershipFlags,Comp.bind_val',Comp.emit_val,ih]
    by_cases hz : z = v
    · subst z; simp
    · simp [Function.update_of_ne hz,hz]

@[simp] theorem buildMembershipFlags_cost {n : ℕ} (vs : List (Fin n)) :
    (buildMembershipFlags vs).cost = n + vs.length := by
  induction vs with
  | nil => simp [buildMembershipFlags]
  | cons v vs ih =>
    simp only [buildMembershipFlags,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons]
    omega

/-- The returned bit array is constructed by actual separator marking, mark scatter,
BFS rerooting at a selected mark, and one postorder subtree-OR sweep. -/
noncomputable def buildSteinerFlags (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) :
    Comp {flags : Fin G.n → Bool // ∀ v, flags v = true ↔ v ∈ steinerSet G T b} := by
  let selected := buildInitialSeparator G T b
  let marks := selected.val.1
  have hne : marks ≠ [] := by
    intro hempty
    have he : markSetA0 G T b = ∅ := by
      rw [← selected.val.2]
      change marks.toFinset = ∅
      rw [hempty]; rfl
    exact (markSetA0_nonempty G T b).ne_empty he
  let rootComp := Comp.emit .arrayRead (marks.head hne)
  let r := rootComp.val
  have hr : r ∈ markSetA0 G T b := by
    rw [← selected.val.2]
    apply List.mem_toFinset.mpr
    exact List.head_mem hne
  let marked := buildMembershipFlags marks
  let rooted := buildRootedTree T r
  let flags := buildMarkedDescendants rooted.val marked.val
  have hm : marked.val = fun a => decide (a ∈ markSetA0 G T b) := by
    rw [buildMembershipFlags_val]
    funext a
    congr 1
    exact propext (by rw [← selected.val.2]; exact List.mem_toFinset.symm)
  have hf : ∀ v, flags.val v = true ↔ v ∈ steinerSet G T b := by
    dsimp only [flags]
    rw [buildRootedTree_val,hm]
    exact buildMarkedDescendants_steiner G T b r hr
  exact { val := ⟨flags.val,hf⟩
          trace := selected.trace ++ rootComp.trace ++ marked.trace ++ rooted.trace ++ flags.trace}

theorem buildInitialSeparator_length (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) :
    (buildInitialSeparator G T b).val.1.length ≤ G.n + 1 := by
  change (chooseSeparatorFallback G.defaultRoot
    (collectSeparatorMarks (buildOwnerSeparator G T b).val.marked (List.finRange G.n)).val).val.length ≤ _
  rw [chooseSeparatorFallback_val]
  split_ifs
  · simp
  · rw [collectSeparatorMarks_val]
    have h := List.length_filter_le (fun v => (buildOwnerSeparator G T b).val.marked v)
      (List.finRange G.n)
    simp only [List.length_finRange] at h
    exact le_trans h (Nat.le_succ _)

theorem buildSteinerFlags_cost (G : PosGraph)
    (T : SpanningTree G.toMultigraph) (b : ℕ) :
    (buildSteinerFlags G T b).cost ≤ 160 * G.n + 12 := by
  have hs := buildInitialSeparator_cost G T b
  have hl := buildInitialSeparator_length G T b
  let selected := buildInitialSeparator G T b
  have hn : selected.val.1 ≠ [] := by
    intro he
    have hh := selected.val.2
    rw [he] at hh
    exact (markSetA0_nonempty G T b).ne_empty hh.symm
  let r := selected.val.1.head hn
  let marked := buildMembershipFlags selected.val.1
  let rooted := buildRootedTree T r
  let flags := buildMarkedDescendants rooted.val marked.val
  have hr := buildRootedTree_cost T r
  have hf := buildMarkedDescendants_cost rooted.val marked.val
  have hm := buildMembershipFlags_cost selected.val.1
  change selected.cost ≤ _ at hs
  change selected.val.1.length ≤ _ at hl
  change rooted.cost ≤ _ at hr
  change flags.cost ≤ _ at hf
  change marked.cost = _ at hm
  unfold buildSteinerFlags
  simp only [Comp.cost,List.length_append]
  change selected.cost + 1 + marked.cost + rooted.cost + flags.cost ≤ _
  omega

end SSSP.Local
