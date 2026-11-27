import SSSP.Local.LocalBlockClosure
import SSSP.Outer.BlockBottleneckPropagation
import SSSP.Primitives.BucketConstruction

/-! Concrete cross-block buckets and tree-closure sweep assembly. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer
open scoped Classical

abbrev WeightedCrossRecord (n b : ℕ) := Fin b × Fin n × Fin n × ℝ

noncomputable def weightedCrossAt {n b : ℕ} (block : Fin n → Fin b) (u : Fin n) :
    List (Fin n × ℝ) → Comp (List (WeightedCrossRecord n b))
  | [] => Comp.pure []
  | p::ps =>
      Comp.bind (Comp.emit .arrayRead (block u)) fun sourceBlock =>
      Comp.bind (Comp.emit .arrayRead (block p.1)) fun targetBlock =>
      Comp.bind (Comp.emit .wordCmp (decide (sourceBlock ≠ targetBlock))) fun different =>
      Comp.bind (Comp.emit .branch different) fun different =>
      Comp.bind (weightedCrossAt block u ps) fun tail =>
        if different then
          Comp.bind (Comp.emit .arrayRead p.2) fun weight =>
            Comp.emit .arrayWrite ((sourceBlock,u,p.1,weight)::tail)
        else Comp.pure tail

theorem weightedCrossAt_val {n b : ℕ} (block : Fin n → Fin b) (u : Fin n)
    (ps : List (Fin n × ℝ)) :
    (weightedCrossAt block u ps).val =
      (ps.filter (fun p => decide (block u ≠ block p.1))).map
        (fun p => (block u,u,p.1,p.2)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [weightedCrossAt, Comp.bind_val', Comp.emit_val]
      by_cases hd : block u = block p.1 <;> simp [hd, ih, Comp.bind_val', Comp.emit_val]

theorem weightedCrossAt_cost {n b : ℕ} (block : Fin n → Fin b) (u : Fin n)
    (ps : List (Fin n × ℝ)) : (weightedCrossAt block u ps).cost ≤ 6*ps.length := by
  induction ps with
  | nil => simp [weightedCrossAt, Comp.pure_cost]
  | cons p ps ih =>
      by_cases hd : block u = block p.1 <;>
        simp [weightedCrossAt, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
          hd, Comp.pure_cost] <;> omega

theorem weightedCrossAt_length {n b : ℕ} (block : Fin n → Fin b) (u : Fin n)
    (ps : List (Fin n × ℝ)) : (weightedCrossAt block u ps).val.length ≤ ps.length := by
  rw [weightedCrossAt_val, List.length_map]
  exact List.length_filter_le _ _

def appendWeightedCross {n b : ℕ} :
    List (WeightedCrossRecord n b) → List (WeightedCrossRecord n b) → Comp (List (WeightedCrossRecord n b))
  | [], tail => Comp.pure tail
  | x::xs, tail => Comp.bind (appendWeightedCross xs tail) fun rest =>
      Comp.emit .arrayWrite (x::rest)

@[simp] theorem appendWeightedCross_val {n b : ℕ} (xs tail : List (WeightedCrossRecord n b)) :
    (appendWeightedCross xs tail).val = xs++tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendWeightedCross, Comp.bind_val', Comp.emit_val, ih]

@[simp] theorem appendWeightedCross_cost {n b : ℕ} (xs tail : List (WeightedCrossRecord n b)) :
    (appendWeightedCross xs tail).cost = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendWeightedCross, Comp.bind_cost', Comp.emit_cost, ih]

noncomputable def collectWeightedCross (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b) :
    List (Fin G.k) → Comp (List (WeightedCrossRecord G.k b))
  | [] => Comp.pure []
  | u::us =>
      Comp.bind (Comp.emit .arrayRead (G.adj u)) fun adjacent =>
      Comp.bind (weightedCrossAt block u adjacent) fun head =>
      Comp.bind (collectWeightedCross G block us) fun tail =>
        appendWeightedCross head tail

theorem collectWeightedCross_val (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b)
    (us : List (Fin G.k)) :
    (collectWeightedCross G block us).val = us.flatMap
      (fun u => ((G.adj u).filter (fun p => decide (block u ≠ block p.1))).map
        (fun p => (block u,u,p.1,p.2))) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [collectWeightedCross, Comp.bind_val', Comp.emit_val,
      appendWeightedCross_val, weightedCrossAt_val, ih]

theorem collectWeightedCross_cost (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b)
    (us : List (Fin G.k)) :
    (collectWeightedCross G block us).cost ≤ us.length + 7*(us.map (fun u => (G.adj u).length)).sum := by
  induction us with
  | nil => simp [collectWeightedCross, Comp.pure_cost]
  | cons u us ih =>
      have hc := weightedCrossAt_cost block u (G.adj u)
      have hl := weightedCrossAt_length block u (G.adj u)
      simp only [collectWeightedCross, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
        appendWeightedCross_cost, List.length_cons, List.map_cons, List.sum_cons]
      omega

theorem collectWeightedCross_length (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b)
    (us : List (Fin G.k)) :
    (collectWeightedCross G block us).val.length ≤ (us.map (fun u => (G.adj u).length)).sum := by
  induction us with
  | nil => simp [collectWeightedCross, Comp.pure_val]
  | cons u us ih =>
      have hl := weightedCrossAt_length block u (G.adj u)
      simp only [collectWeightedCross, Comp.bind_val', Comp.emit_val,
        appendWeightedCross_val, List.length_append, List.map_cons, List.sum_cons]
      omega

noncomputable def buildWeightedCrossBuckets (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b) :
    Comp (Fin b → List (Fin G.k × Fin G.k × ℝ)) :=
  Comp.bind (collectWeightedCross G block (List.finRange G.k)) fun records =>
    buildBuckets Prod.fst Prod.snd records

theorem buildWeightedCrossBuckets_mem (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b)
    (B : Fin b) (u v : Fin G.k) (w : ℝ) :
    (u,v,w) ∈ (buildWeightedCrossBuckets G block).val B ↔
      block u = B ∧ block v ≠ B ∧ (v,w) ∈ G.adj u := by
  simp only [buildWeightedCrossBuckets, Comp.bind_val', buildBuckets_mem,
    collectWeightedCross_val, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨C,x,y,t⟩,⟨z,⟨p,⟨hAdj,hd⟩,he⟩⟩,hC,hPayload⟩
    have he' : C=block z ∧ x=z ∧ y=p.1 ∧ t=p.2 := by
      simpa only [Prod.mk.injEq] using he.symm
    have hp' : x=u ∧ y=v ∧ t=w := by simpa only [Prod.mk.injEq] using hPayload
    rcases p with ⟨a,d⟩
    dsimp only at he' hp'
    rcases he' with ⟨rfl,rfl,rfl,rfl⟩
    rcases hp' with ⟨rfl,rfl,rfl⟩
    exact ⟨hC,by simpa only [←hC] using Ne.symm hd,hAdj⟩
  · rintro ⟨hu,hv,he⟩
    exact ⟨(block u,u,v,w),⟨u,(v,w),⟨he,by simpa only [hu] using Ne.symm hv⟩,rfl⟩,hu,rfl⟩

theorem weightedAdjacentLength (G : WeightedDigraph) :
    ((List.finRange G.k).map (fun u => (G.adj u).length)).sum ≤ G.l := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  exact G.adj_sum_len

theorem buildWeightedCrossBuckets_cost (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b) :
    (buildWeightedCrossBuckets G block).cost ≤ b + G.k + 11*G.l := by
  have hc := collectWeightedCross_cost G block (List.finRange G.k)
  have hl := collectWeightedCross_length G block (List.finRange G.k)
  have ha := weightedAdjacentLength G
  simp only [List.length_finRange] at hc
  simp only [buildWeightedCrossBuckets, Comp.bind_cost', buildBuckets_cost]
  omega

/-- The operation implementing a block closure is the retained tree algorithm,
not an arbitrary function with an assigned budget. Cross edges are the buckets
actually produced by scanning the stored weighted adjacency lists. -/
noncomputable def buildTreeBlockSystem (G : WeightedDigraph) {b : ℕ}
    (block : Fin G.k → Fin b)
    (blocks : ∀ B, EmbeddedTreeBlock G (fun v => block v = B)) :
    Comp (BlockBottleneckSystem G) :=
  let cross := buildWeightedCrossBuckets G block
  {val := {
    numBlocks := b
    blockOf := block
    crossEdges := cross.val
    cross_mem := buildWeightedCrossBuckets_mem G block
    close := fun B => (blocks B).close
    close_mono := fun B => (blocks B).close_mono
    close_outside := fun B labels v hv => (blocks B).close_outside labels v hv
    close_nonneg := fun B => (blocks B).close_nonneg
    close_internal := fun B => (blocks B).close_internal
    close_lower := fun B seed labels hn hf => (blocks B).close_lower seed labels hn hf
    closeBudget := fun B => 106*(blocks B).graph.n+4
    close_cost := fun B => (blocks B).close_cost }, trace := cross.trace}

@[simp] theorem buildTreeBlockSystem_cost (G : WeightedDigraph) {b : ℕ}
    (block : Fin G.k → Fin b) (blocks : ∀ B, EmbeddedTreeBlock G (fun v => block v = B)) :
    (buildTreeBlockSystem G block blocks).cost ≤ b + G.k + 11*G.l :=
  buildWeightedCrossBuckets_cost G block

theorem buildWeightedCrossBuckets_size (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b) :
    (∑ B : Fin b, ((buildWeightedCrossBuckets G block).val B).length) ≤ G.l := by
  let records := (collectWeightedCross G block (List.finRange G.k)).val
  have hsize : records.length ≤ G.l :=
    (collectWeightedCross_length G block (List.finRange G.k)).trans (weightedAdjacentLength G)
  have he := bucket_sum_length Prod.fst Prod.snd records
  simp only [buildWeightedCrossBuckets, Comp.bind_val', buildBuckets_val]
  exact he.le.trans hsize

theorem embeddedBlock_card (G : WeightedDigraph) (region : Fin G.k → Prop)
    (N : EmbeddedTreeBlock G region) : N.graph.n = Fintype.card {v : Fin G.k // region v} := by
  let f : Fin N.graph.n → {v : Fin G.k // region v} :=
    fun i => ⟨N.embed i,(N.range_iff _).mpr ⟨i,rfl⟩⟩
  have hf : Function.Injective f := fun i j h => N.injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨i,hi⟩ := (N.range_iff v.val).mp v.property
    exact ⟨i,Subtype.ext hi⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)

theorem treeBlocks_total_size (G : WeightedDigraph) {b : ℕ} (block : Fin G.k → Fin b)
    (blocks : ∀ B, EmbeddedTreeBlock G (fun v => block v = B)) :
    (∑ B : Fin b, (blocks B).graph.n) = G.k := by
  simp_rw [embeddedBlock_card G]
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin G.k)) (Finset.univ : Finset (Fin b)) block
  simpa only [Fintype.card_subtype, Finset.mem_univ, Finset.filter_true,
    Finset.card_univ, Fintype.card_fin] using h

noncomputable def runTreeBlockSweep (G : WeightedDigraph) {b : ℕ}
    (block : Fin G.k → Fin b) (blocks : ∀ B, EmbeddedTreeBlock G (fun v => block v = B))
    (order : List (Fin b)) (seed : Fin G.k → WithTop ℝ) : Comp (Fin G.k → WithTop ℝ) :=
  let systemRun := buildTreeBlockSystem G block blocks
  let sweepRun := systemRun.val.sweep order seed
  ⟨sweepRun.val,systemRun.trace ++ sweepRun.trace⟩

theorem runTreeBlockSweep_correct (G : WeightedDigraph) {b : ℕ}
    (block : Fin G.k → Fin b) (blocks : ∀ B, EmbeddedTreeBlock G (fun v => block v = B))
    (rank : Fin b → ℕ)
    (harc : ∀ u v w, (v,w) ∈ G.adj u → block u ≠ block v → rank (block u) < rank (block v))
    (order : List (Fin b)) (hsorted : order.Pairwise (fun B C => rank B < rank C))
    (hcover : ∀ B, B ∈ order) (seed : Fin G.k → WithTop ℝ) (hn : ∀ v, 0 ≤ seed v) :
    ∀ v lo, lo ≤ (runTreeBlockSweep G block blocks order seed).val v ↔
      ∀ s (p : G.Walk s v), lo ≤ carryBottleneck p (seed s) :=
  ((buildTreeBlockSystem G block blocks).val).sweep_correct rank harc order hsorted hcover seed hn

theorem runTreeBlockSweep_cost (G : WeightedDigraph) {b : ℕ}
    (block : Fin G.k → Fin b) (blocks : ∀ B, EmbeddedTreeBlock G (fun v => block v = B))
    (order : List (Fin b)) (horder : order.Perm (List.finRange b))
    (seed : Fin G.k → WithTop ℝ) :
    (runTreeBlockSweep G block blocks order seed).cost ≤ 107*G.k + 5*b + 19*G.l := by
  have hp := buildTreeBlockSystem_cost G block blocks
  have hs := ((buildTreeBlockSystem G block blocks).val).sweep_cost_all order horder seed
  have hc := buildWeightedCrossBuckets_size G block
  have hn := treeBlocks_total_size G block blocks
  change _ ≤ (∑ B : Fin b, (106*(blocks B).graph.n+4)) +
    8*∑ B : Fin b, ((buildWeightedCrossBuckets G block).val B).length at hs
  have hbudget : (∑ B : Fin b, (106*(blocks B).graph.n+4)) = 106*G.k+4*b := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hn]
    simp
    omega
  rw [hbudget] at hs
  simp only [runTreeBlockSweep, Comp.cost, List.length_append]
  change (buildTreeBlockSystem G block blocks).cost +
    ((buildTreeBlockSystem G block blocks).val.sweep order seed).cost ≤ _
  omega

end SSSP.Local
