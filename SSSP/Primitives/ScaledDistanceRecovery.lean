import SSSP.Primitives.GraphScaling
import SSSP.Primitives.TightParentSemantics
import SSSP.Primitives.RootValueSweep

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Local

noncomputable def readRecoveredWeight (G : Multigraph)
    (edges : Fin G.n → Option (Fin G.n × Fin G.m)) (v : Fin G.n) : Comp ℝ :=
  Comp.bind (Comp.emit .arrayRead (edges v)) fun edge =>
    match edge with
    | none => Comp.emit .realZero (0 : ℝ)
    | some pe => Comp.emit .arrayRead (G.w pe.2)

theorem readRecoveredWeight_cost (G : Multigraph)
    (edges : Fin G.n → Option (Fin G.n × Fin G.m)) (v : Fin G.n) :
    (readRecoveredWeight G edges v).cost ≤ 2 := by
  cases hp : edges v <;>
    simp [readRecoveredWeight,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hp]

noncomputable def readZeroRoot {n : ℕ} (_v : Fin n) : Comp (ℝ × ℝ) :=
  Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero => Comp.pure (zero,zero)

@[simp] theorem readZeroRoot_val {n : ℕ} (v : Fin n) : (readZeroRoot v).val = (0,0) := rfl
@[simp] theorem readZeroRoot_cost {n : ℕ} (v : Fin n) : (readZeroRoot v).cost = 1 := rfl

noncomputable def extractRootDistances {n : ℕ} (values : RootValues n) :
    List (Fin n) → Comp (Fin n → ℝ)
  | [] => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
      Comp.emitN .arrayWrite n (fun _ => zero)
  | v :: vs => Comp.bind (extractRootDistances values vs) fun out =>
      Comp.bind (Comp.emit .arrayRead (values v).2) fun distance =>
        Comp.emit .arrayWrite (Function.update out v distance)

theorem extractRootDistances_cost {n : ℕ} (values : RootValues n) (vs : List (Fin n)) :
    (extractRootDistances values vs).cost = 1+n+2*vs.length := by
  induction vs with
  | nil => simp [extractRootDistances]
  | cons v vs ih =>
    simp only [extractRootDistances,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      ih,List.length_cons]
    omega

theorem extractRootDistances_val {n : ℕ} (values : RootValues n) (vs : List (Fin n))
    (v : Fin n) (hv : v ∈ vs) :
    (extractRootDistances values vs).val v = (values v).2 := by
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [extractRootDistances,Comp.bind_val',Comp.emit_val]
    by_cases he : v = w
    · subst v; exact Function.update_self ..
    · rw [Function.update_of_ne he]
      exact ih (List.mem_of_ne_of_mem he hv)

/-- The rank below is a proof of acyclicity of the returned BFS parent array.
The topological-order constructor inspects the parent array, not the rank. -/
noncomputable def tightRecoveryRank (G : Multigraph) (s : Fin G.n)
    (labels : Fin G.n → ℝ) :
    {rank : Fin G.n → ℕ // ∀ v p,
      (buildTightParents G s labels).val.1.parent v = some p → rank p < rank v} :=
  ⟨(buildTightParents_rank G s labels).choose,(buildTightParents_rank G s labels).choose_spec⟩

/-- Recover original numeric distances from scaled labels using tight edges,
an actual BFS parent tree, original edge weights, and additions only. -/
noncomputable def recoverScaledDistances (G : PosGraph) (shift : ℕ) (s : Fin G.n)
    (labels : Fin G.n → ℝ) : Comp (Fin G.n → ℝ) :=
  let scaled := scaledPosGraph G shift
  let parents : Comp (SearchResult G.n × (Fin G.n → Option (Fin G.n × Fin G.m))) :=
    buildTightParents scaled.toMultigraph s labels
  let rank := tightRecoveryRank scaled.toMultigraph s labels
  let order := buildParentOrder parents.val.1.parent rank.val rank.property
  let sums := buildRootValues parents.val.1.parent order.val
    (readRecoveredWeight G.toMultigraph parents.val.2) readZeroRoot
  let distances := extractRootDistances sums.val (List.finRange G.n)
  {val := distances.val,
   trace := parents.trace ++ order.trace ++ sums.trace ++ distances.trace}

theorem recoverScaledDistances_cost (G : PosGraph) (shift : ℕ) (s : Fin G.n)
    (labels : Fin G.n → ℝ) :
    (recoverScaledDistances G shift s labels).cost ≤ 51*G.m+49*G.n+5 := by
  let scaled := scaledPosGraph G shift
  let parents : Comp (SearchResult G.n × (Fin G.n → Option (Fin G.n × Fin G.m))) :=
    buildTightParents scaled.toMultigraph s labels
  let rank := tightRecoveryRank scaled.toMultigraph s labels
  let order := buildParentOrder parents.val.1.parent rank.val rank.property
  let sums := buildRootValues parents.val.1.parent order.val
    (readRecoveredWeight G.toMultigraph parents.val.2) readZeroRoot
  let distances := extractRootDistances sums.val (List.finRange G.n)
  have hp := buildTightParents_cost scaled.toMultigraph s labels
  have ho := buildParentOrder_cost parents.val.1.parent rank.val rank.property
  have hs := buildRootValues_cost parents.val.1.parent order.val
    (readRecoveredWeight G.toMultigraph parents.val.2) readZeroRoot 2 1
    (readRecoveredWeight_cost G.toMultigraph parents.val.2) (by intro v; exact le_rfl)
  have hd := extractRootDistances_cost sums.val (List.finRange G.n)
  try simp only [List.length_finRange] at hd
  change parents.cost ≤ 51*G.m+10*G.n+2 at hp
  change order.cost ≤ 21*G.n+1 at ho
  change sums.cost ≤ 15*G.n+1 at hs
  change distances.cost = 1+G.n+2*G.n at hd
  change (parents.trace ++ order.trace ++ sums.trace ++ distances.trace).length ≤ _
  simp only [List.length_append]
  change parents.cost+order.cost+sums.cost+distances.cost ≤ _
  omega

theorem recoverScaledDistances_correct (G : PosGraph) (shift : ℕ) (s : Fin G.n)
    (labels : Fin G.n → ℝ)
    (hlabels : ∀ v, (labels v : WithTop ℝ) = (scaledPosGraph G shift).dist s v) :
    ∀ v, ((recoverScaledDistances G shift s labels).val v : WithTop ℝ) = G.dist s v := by
  let scaled := scaledPosGraph G shift
  let parents : Comp (SearchResult G.n × (Fin G.n → Option (Fin G.n × Fin G.m))) :=
    buildTightParents scaled.toMultigraph s labels
  let rank := tightRecoveryRank scaled.toMultigraph s labels
  let order := buildParentOrder parents.val.1.parent rank.val rank.property
  let readWeight := readRecoveredWeight G.toMultigraph parents.val.2
  let sums := buildRootValues parents.val.1.parent order.val readWeight readZeroRoot
  let d : Fin G.n → ℝ := fun v => (G.dist s v).untopD 0
  have hd : ∀ v, (d v : WithTop ℝ) = G.dist s v := by
    intro v
    obtain ⟨dv,hv,_,_,_⟩ := G.dist_eq_coe_of_reachable (G.connected s v)
    simp [d,hv]
  have hd0 : d s = 0 := by
    have h := hd s
    rw [G.dist_self] at h
    exact WithTop.coe_inj.mp h
  let scale : ℝ := 2^shift
  have hscale : 0 < scale := by positivity
  have hl : ∀ v, labels v = scale*d v := by
    intro v
    have h := hlabels v
    rw [scaledPosGraph_dist,← hd v,← WithTop.coe_mul] at h
    exact WithTop.coe_inj.mp h
  have hc := buildTightParents_correct scaled.toMultigraph s labels
  have hnone : ∀ v, parents.val.1.parent v = none → v = s := by
    intro v hp
    by_contra hne
    obtain ⟨p,e,he⟩ := buildTightParents_complete scaled.toMultigraph s labels hlabels v
      (scaled.connected s v) hne
    have h := hc.1 v
    change (parents.val.2 v).map Prod.fst = parents.val.1.parent v at h
    rw [show parents.val.2 v = some (p,e) from he,hp] at h
    cases h
  have hrec : ∀ v, d v = match parents.val.1.parent v with
      | none => (readZeroRoot v).val.2
      | some p => d p + (readWeight v).val := by
    intro v
    cases hp : parents.val.1.parent v with
    | none =>
      have hv := hnone v hp
      simpa only [readZeroRoot_val,hv] using hd0
    | some p =>
      have hproject := hc.1 v
      change (parents.val.2 v).map Prod.fst = parents.val.1.parent v at hproject
      rw [hp] at hproject
      cases he : parents.val.2 v with
      | none => simp [he] at hproject
      | some pe =>
        rw [he] at hproject
        have hpe : pe.1 = p := Option.some.inj hproject
        have ht := hc.2.2.1 v pe.1 pe.2 he
        have heq : scale*d pe.1 + scale*G.w pe.2 = scale*d v := by
          have hwscale : scaled.w pe.2 = scale*G.w pe.2 := rfl
          rw [hl pe.1,hl v,hwscale] at ht
          exact ht.2
        have hmul : scale*(d pe.1+G.w pe.2) = scale*d v := by
          rw [mul_add]; exact heq
        have hdist : d pe.1+G.w pe.2 = d v :=
          mul_left_cancel₀ (ne_of_gt hscale) hmul
        have hw : (readWeight v).val = G.w pe.2 := by
          simp [readWeight,readRecoveredWeight,Comp.bind_val',Comp.emit_val,he]
        rw [hw,← hpe]
        exact hdist.symm
  have hs := buildRootValues_distance_correct (n := G.n) parents.val.1.parent order.val readWeight
    readZeroRoot d (by
      intro v
      cases hp : parents.val.1.parent v <;> simpa only [hp,readZeroRoot_val] using hrec v)
  intro v
  change ((extractRootDistances sums.val (List.finRange G.n)).val v : WithTop ℝ) = _
  rw [extractRootDistances_val sums.val _ v (List.mem_finRange v)]
  rw [show (sums.val v).2 = d v from hs v]
  exact hd v

end SSSP.Primitives
