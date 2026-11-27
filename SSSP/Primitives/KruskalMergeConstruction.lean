import SSSP.Primitives.UnionFind

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- The component roots read before a merge and the representative retained by
union-by-rank. All four operations consume the preceding operation's state. -/
structure MergeRepresentatives (n : ℕ) where
  left : Fin n
  right : Fin n
  joined : Fin n
  state : UFState n

noncomputable def findMergeRepresentatives {n : ℕ} (s : UFState n)
    (x y : Fin n) : Comp (MergeRepresentatives n) :=
  Comp.bind (ufFind s x) fun a =>
    Comp.bind (ufFind a.2 y) fun b =>
      Comp.bind (ufUnion b.2 a.1 b.1) fun c =>
        Comp.bind (ufFind c a.1) fun d =>
          Comp.pure ⟨a.1,b.1,d.1,d.2⟩

theorem findMergeRepresentatives_inv {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y : Fin n) :
    UFInv (findMergeRepresentatives s x y).val.state := by
  obtain ⟨_,_,_,_,ha,_,_⟩ := ufFind_spec hs x
  obtain ⟨_,_,_,_,hb,_,_⟩ := ufFind_spec ha y
  have hc := (ufUnion_spec hb (ufFind s x).val.1
    (ufFind (ufFind s x).val.2 y).val.1).1
  obtain ⟨_,_,_,_,hd,_,_⟩ := ufFind_spec hc (ufFind s x).val.1
  exact hd

theorem findMergeRepresentatives_components {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y : Fin n) :
    let out := (findMergeRepresentatives s x y).val
    out.left = rootOf s x ∧ out.right = rootOf s y ∧
      ∀ u v, rootOf out.state u = rootOf out.state v ↔
        rootOf s u = rootOf s v ∨
        (rootOf s u = rootOf s x ∧ rootOf s v = rootOf s y) ∨
        (rootOf s u = rootOf s y ∧ rootOf s v = rootOf s x) := by
  let a := (ufFind s x).val
  let b := (ufFind a.2 y).val
  let c := (ufUnion b.2 a.1 b.1).val
  obtain ⟨hax,_,_,har,hai,_,_⟩ := ufFind_spec hs x
  obtain ⟨hby,_,_,hbr,hbi,_,_⟩ := ufFind_spec hai y
  obtain ⟨hci,hcu⟩ := ufUnion_spec hbi a.1 b.1
  obtain ⟨_,_,_,hdr,_,_,_⟩ := ufFind_spec hci a.1
  have hbroot : ∀ u, rootOf b.2 u = rootOf s u := fun u => (hbr u).trans (har u)
  have hax' : a.1 = rootOf s x := hax
  have hby' : b.1 = rootOf s y := hby.trans (har y)
  have hleft : rootOf b.2 a.1 = rootOf s x := by
    rw [hbroot,hax']
    exact rootOf_of_isRoot hs (rootOf_isRoot hs x)
  have hright : rootOf b.2 b.1 = rootOf s y := by
    rw [hbroot,hby']
    exact rootOf_of_isRoot hs (rootOf_isRoot hs y)
  refine ⟨hax',hby',?_⟩
  intro u v
  change rootOf (ufFind c a.1).val.2 u = rootOf (ufFind c a.1).val.2 v ↔ _
  rw [hdr u,hdr v,hcu u v,hbroot u,hbroot v,hleft,hright]

theorem findMergeRepresentatives_joined {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y : Fin n) :
    let out := (findMergeRepresentatives s x y).val
    out.joined = rootOf out.state x := by
  let a := (ufFind s x).val
  let b := (ufFind a.2 y).val
  let c := (ufUnion b.2 a.1 b.1).val
  obtain ⟨hax,_,_,har,hai,_,_⟩ := ufFind_spec hs x
  obtain ⟨_,_,_,hbr,hbi,_,_⟩ := ufFind_spec hai y
  obtain ⟨hci,hcu⟩ := ufUnion_spec hbi a.1 b.1
  obtain ⟨hdx,_,_,hdr,_,_,_⟩ := ufFind_spec hci a.1
  have hsame : rootOf b.2 a.1 = rootOf b.2 x := by
    rw [hbr,hbr,har,har,hax]
    exact rootOf_of_isRoot hs (rootOf_isRoot hs x)
  have hcroot : rootOf c a.1 = rootOf c x := (hcu a.1 x).mpr (Or.inl hsame)
  change (ufFind c a.1).val.1 = rootOf (ufFind c a.1).val.2 x
  rw [hdx,hdr]
  exact hcroot

theorem findMergeRepresentatives_outside {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y u : Fin n)
    (hux : rootOf s u ≠ rootOf s x) (huy : rootOf s u ≠ rootOf s y) :
    rootOf (findMergeRepresentatives s x y).val.state u = rootOf s u := by
  let a := (ufFind s x).val
  let b := (ufFind a.2 y).val
  let c := (ufUnion b.2 a.1 b.1).val
  obtain ⟨hax,_,_,har,hai,_,_⟩ := ufFind_spec hs x
  obtain ⟨hby,_,_,hbr,hbi,_,_⟩ := ufFind_spec hai y
  have hci := (ufUnion_spec hbi a.1 b.1).1
  obtain ⟨_,_,_,hdr,_,_,_⟩ := ufFind_spec hci a.1
  have hbroot : ∀ v, rootOf b.2 v = rootOf s v := fun v => (hbr v).trans (har v)
  have hleft : rootOf b.2 a.1 = rootOf s x := by
    rw [hbroot,hax]
    exact rootOf_of_isRoot hs (rootOf_isRoot hs x)
  have hright : rootOf b.2 b.1 = rootOf s y := by
    rw [hbroot,hby,har]
    exact rootOf_of_isRoot hs (rootOf_isRoot hs y)
  have hc := ufUnion_rootOf_of_ne hbi a.1 b.1 u
    (by rw [hbroot,hleft]; exact hux) (by rw [hbroot,hright]; exact huy)
  change rootOf (ufFind c a.1).val.2 u = rootOf s u
  rw [hdr,hc,hbroot]

theorem findMergeRepresentatives_joined_mem {n : ℕ} (s : UFState n)
    (hs : UFInv s) (x y : Fin n) :
    (findMergeRepresentatives s x y).val.joined = rootOf s x ∨
      (findMergeRepresentatives s x y).val.joined = rootOf s y := by
  let a := (ufFind s x).val
  let b := (ufFind a.2 y).val
  let c := (ufUnion b.2 a.1 b.1).val
  obtain ⟨hax,_,_,har,hai,_,_⟩ := ufFind_spec hs x
  obtain ⟨hby,_,_,hbr,hbi,_,_⟩ := ufFind_spec hai y
  have hci := (ufUnion_spec hbi a.1 b.1).1
  obtain ⟨hdx,_,_,_,_,_,_⟩ := ufFind_spec hci a.1
  have hbroot : ∀ v, rootOf b.2 v = rootOf s v := fun v => (hbr v).trans (har v)
  have hleft : rootOf b.2 a.1 = rootOf s x := by
    rw [hbroot,hax]
    exact rootOf_of_isRoot hs (rootOf_isRoot hs x)
  have hright : rootOf b.2 b.1 = rootOf s y := by
    rw [hbroot,hby,har]
    exact rootOf_of_isRoot hs (rootOf_isRoot hs y)
  have hm := ufUnion_rootOf_mem hbi a.1 b.1
  change (ufFind c a.1).val.1 = rootOf s x ∨ (ufFind c a.1).val.1 = rootOf s y
  rw [hdx]
  change rootOf c a.1 = rootOf b.2 a.1 ∨ rootOf c a.1 = rootOf b.2 b.1 at hm
  rw [hleft,hright] at hm
  exact hm

theorem findMergeRepresentatives_cost {n : ℕ} (s : UFState n)
    (hs : UFInv s) (hn : 1 ≤ n) (x y : Fin n) :
    (findMergeRepresentatives s x y).cost + 3 * ufPotential s ≤
      63 + 3 * ufPotential (findMergeRepresentatives s x y).val.state := by
  let a := (ufFind s x).val
  let b := (ufFind a.2 y).val
  let c := (ufUnion b.2 a.1 b.1).val
  obtain ⟨_,_,_,_,ha,_,_⟩ := ufFind_spec hs x
  obtain ⟨_,_,_,_,hb,_,_⟩ := ufFind_spec ha y
  have hc := (ufUnion_spec hb a.1 b.1).1
  have h1 := ufFind_amortized hs hn x
  have h2 := ufFind_amortized ha hn y
  have h3 := ufUnion_amortized hb hn a.1 b.1
  have h4 := ufFind_amortized hc hn a.1
  simp only [findMergeRepresentatives, Comp.bind_cost', Comp.bind_val', Comp.pure_cost, Comp.pure_val, add_zero]
  dsimp only [a,b,c] at h1 h2 h3 h4 ⊢
  omega

/-- Runtime arrays for a Kruskal reconstruction forest. Component metadata is
indexed by union-find representatives; forest nodes have a separate index type. -/
structure KruskalMergeState (n k : ℕ) where
  components : UFState n
  componentNode : Fin n → Fin k
  parent : Fin k → Option (Fin k)
  height : Fin k → ℝ

noncomputable def kruskalMergeStep {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ) : Comp (KruskalMergeState n k) :=
  Comp.bind (findMergeRepresentatives s.components x y) fun reps =>
    Comp.bind (Comp.emit .wordCmp (decide (reps.left = reps.right))) fun same =>
      if same then Comp.pure {s with components := reps.state}
      else Comp.bind (Comp.emit .arrayRead (s.componentNode reps.left)) fun left =>
        Comp.bind (Comp.emit .arrayRead (s.componentNode reps.right)) fun right =>
          Comp.bind (Comp.emit .arrayWrite (Function.update s.parent left (some fresh))) fun p =>
            Comp.bind (Comp.emit .arrayWrite (Function.update p right (some fresh))) fun p' =>
              Comp.bind (Comp.emit .realCopy weight) fun w =>
                Comp.bind (Comp.emit .arrayWrite (Function.update s.height fresh w)) fun heights =>
                  Comp.bind (Comp.emit .arrayWrite
                    (Function.update s.componentNode reps.joined fresh)) fun nodes =>
                      Comp.pure ⟨reps.state,nodes,p',heights⟩

theorem kruskalMergeStep_inv {n k : ℕ} (s : KruskalMergeState n k)
    (hs : UFInv s.components) (x y : Fin n) (fresh : Fin k) (weight : ℝ) :
    UFInv (kruskalMergeStep s x y fresh weight).val.components := by
  have h := findMergeRepresentatives_inv s.components hs x y
  by_cases he : (findMergeRepresentatives s.components x y).val.left =
      (findMergeRepresentatives s.components x y).val.right
  all_goals simpa [kruskalMergeStep,he,Comp.bind_val',Comp.emit_val,Comp.pure_val] using h

theorem kruskalMergeStep_cost {n k : ℕ} (s : KruskalMergeState n k)
    (hs : UFInv s.components) (hn : 1 ≤ n)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ) :
    (kruskalMergeStep s x y fresh weight).cost + 3 * ufPotential s.components ≤
      71 + 3 * ufPotential (kruskalMergeStep s x y fresh weight).val.components := by
  have h := findMergeRepresentatives_cost s.components hs hn x y
  by_cases he : (findMergeRepresentatives s.components x y).val.left =
      (findMergeRepresentatives s.components x y).val.right
  all_goals simp [kruskalMergeStep,he,Comp.bind_cost',Comp.bind_val',Comp.emit_val,Comp.emit_cost,Comp.pure_cost,Comp.pure_val]
  all_goals omega

@[simp] theorem kruskalMergeStep_val {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ) :
    (kruskalMergeStep s x y fresh weight).val =
      let reps := (findMergeRepresentatives s.components x y).val
      if reps.left = reps.right then {s with components := reps.state}
      else ⟨reps.state,Function.update s.componentNode reps.joined fresh,
        Function.update (Function.update s.parent (s.componentNode reps.left) (some fresh))
          (s.componentNode reps.right) (some fresh),Function.update s.height fresh weight⟩ := by
  by_cases he : (findMergeRepresentatives s.components x y).val.left =
      (findMergeRepresentatives s.components x y).val.right
  all_goals simp [kruskalMergeStep,he,Comp.bind_val',Comp.emit_val,Comp.pure_val]

/-- Increasing node identifiers certify acyclicity without reading a semantic
path or a semantic bottleneck during reconstruction. -/
def MergeParentsIncreasing {n k : ℕ} (s : KruskalMergeState n k) : Prop :=
  ∀ u v, s.parent u = some v → u.val < v.val

theorem kruskalMergeStep_parents {n k : ℕ} (s : KruskalMergeState n k)
    (x y : Fin n) (fresh : Fin k) (weight : ℝ)
    (hp : MergeParentsIncreasing s)
    (hf : ∀ r, (s.componentNode r).val < fresh.val) :
    MergeParentsIncreasing (kruskalMergeStep s x y fresh weight).val ∧
      ∀ r, ((kruskalMergeStep s x y fresh weight).val.componentNode r).val ≤ fresh.val := by
  rw [kruskalMergeStep_val]
  dsimp only
  split_ifs with he
  · exact ⟨hp,fun r => (hf r).le⟩
  · constructor
    · intro u v huv
      dsimp only at huv
      by_cases hright : u = s.componentNode (findMergeRepresentatives s.components x y).val.right
      · subst u
        simp only [Function.update_self] at huv
        cases huv
        exact hf _
      · rw [Function.update_of_ne hright] at huv
        by_cases hleft : u = s.componentNode (findMergeRepresentatives s.components x y).val.left
        · subst u
          simp only [Function.update_self] at huv
          cases huv
          exact hf _
        · rw [Function.update_of_ne hleft] at huv
          exact hp u v huv
    · intro r
      dsimp only
      by_cases hr : r = (findMergeRepresentatives s.components x y).val.joined
      · subst r; simp only [Function.update_self,le_refl]
      · rw [Function.update_of_ne hr]
        exact (hf r).le

structure KruskalMergeEvent (n k : ℕ) where
  src : Fin n
  dst : Fin n
  node : Fin k
  weight : ℝ

noncomputable def kruskalMergeLoop {n k : ℕ} :
    List (KruskalMergeEvent n k) → KruskalMergeState n k → Comp (KruskalMergeState n k)
  | [], s => Comp.pure s
  | e :: es, s => Comp.bind (kruskalMergeStep s e.src e.dst e.node e.weight) fun next =>
      kruskalMergeLoop es next

theorem kruskalMergeLoop_amortized {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (s : KruskalMergeState n k) (hs : UFInv s.components) (hn : 1 ≤ n) :
    UFInv (kruskalMergeLoop events s).val.components ∧
    (kruskalMergeLoop events s).cost + 3 * ufPotential s.components ≤
      71 * events.length + 3 * ufPotential (kruskalMergeLoop events s).val.components := by
  induction events generalizing s with
  | nil => simp [kruskalMergeLoop,hs]
  | cons e events ih =>
    have hv := kruskalMergeStep_inv s hs e.src e.dst e.node e.weight
    have hc := kruskalMergeStep_cost s hs hn e.src e.dst e.node e.weight
    obtain ⟨hv',hc'⟩ := ih (kruskalMergeStep s e.src e.dst e.node e.weight).val hv
    simp only [kruskalMergeLoop,Comp.bind_val',Comp.bind_cost',List.length_cons]
    exact ⟨hv', by omega⟩

theorem kruskalMergeLoop_parents {n k : ℕ} (events : List (KruskalMergeEvent n k))
    (s : KruskalMergeState n k) (hp : MergeParentsIncreasing s)
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (s.componentNode r).val < e.node.val) :
    MergeParentsIncreasing (kruskalMergeLoop events s).val := by
  induction events generalizing s with
  | nil => exact hp
  | cons e events ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp horder
    obtain ⟨hp',hf'⟩ := kruskalMergeStep_parents s e.src e.dst e.node e.weight hp
      (hf e (List.mem_cons_self))
    exact ih (kruskalMergeStep s e.src e.dst e.node e.weight).val hp' htail
      (fun f hfm r => lt_of_le_of_lt (hf' r) (hhead f hfm))

noncomputable def kruskalMergeInit {n k : ℕ} (leaf : Fin n → Fin k) :
    Comp (KruskalMergeState n k) :=
  Comp.bind (ufInit n) fun components =>
    Comp.emitN .arrayWrite (n + 2 * k) ⟨components,leaf,fun _ => none,fun _ => 0⟩

noncomputable def buildKruskalMerges {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) : Comp (KruskalMergeState n k) :=
  Comp.bind (kruskalMergeInit leaf) fun initial => kruskalMergeLoop events initial

theorem buildKruskalMerges_inv {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (hn : 1 ≤ n) :
    UFInv (buildKruskalMerges leaf events).val.components :=
  (kruskalMergeLoop_amortized events (kruskalMergeInit leaf).val (ufInit_inv n) hn).1

theorem buildKruskalMerges_parents {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k))
    (horder : events.Pairwise fun a b => a.node.val < b.node.val)
    (hf : ∀ e ∈ events, ∀ r, (leaf r).val < e.node.val) :
    MergeParentsIncreasing (buildKruskalMerges leaf events).val := by
  apply kruskalMergeLoop_parents events (kruskalMergeInit leaf).val _ horder hf
  intro u v huv
  change none = some v at huv
  cases huv

/-- Actual union-find, component-root reads, and reconstruction-parent/height
writes, including initialization. Sorting and forest query preprocessing are
separate operations. -/
theorem buildKruskalMerges_cost {n k : ℕ} (leaf : Fin n → Fin k)
    (events : List (KruskalMergeEvent n k)) (hn : 1 ≤ n) :
    (buildKruskalMerges leaf events).cost ≤
      71 * events.length + 3 * n * ufB1 n + 9 * n + 2 * k := by
  have hi := ufInit_inv n
  obtain ⟨hf,hc⟩ := kruskalMergeLoop_amortized events (kruskalMergeInit leaf).val hi hn
  have hp := ufPotential_le hf hn
  have hz := ufPotential_init n
  have hinit : (kruskalMergeInit leaf).cost = 3 * n + 2 * k := by
    simp [kruskalMergeInit,ufInit,Comp.bind_cost',Comp.emitN_cost]
    omega
  have hzero : ufPotential (kruskalMergeInit leaf).val.components = 0 := hz
  simp only [buildKruskalMerges,Comp.bind_cost']
  rw [hinit]
  rw [hzero] at hc
  nlinarith

end SSSP.Primitives
