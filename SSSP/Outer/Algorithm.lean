import SSSP.Model.Graph
import SSSP.Model.Asymptotics
import SSSP.Model.CostModel
import SSSP.Primitives.SearchSelect
import SSSP.Primitives.MST
import SSSP.Local.OwnerDecomposition
import SSSP.Local.Substitution
import SSSP.Routing.RouteCertificates
import SSSP.Auxiliary.OwnerCoordinate
import SSSP.Evaluation.Hierarchy
import SSSP.Evaluation.Normalization
import SSSP.Outer.ZeroContraction
import SSSP.Outer.ScalesAndSubstitution
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Section 8.3 (Part 1): Algorithm 7 (`ShortestPaths`) and Exactness

Defines the helper subroutines (`pruneHierarchyLinks`, `extractMinEmitted`, `extractRealDist`,
`mkOuterSeeded`, `singletonBranch`, `boundedBranch`), Algorithm 7 (`shortestPaths`), and its
exact correctness theorem (`shortestPaths_correct`).
-/

set_option autoImplicit false

namespace SSSP.Outer

open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary SSSP.Evaluation

/-! ## Section 1: Pruning Hierarchy Connecting Links to `≤ 2 * D.N` -/

section PruneLinks

variable {phys : Multigraph} {D : StateGraph phys}

private def ChildLinkStep (H : OrderedHierarchy D) (C : Fin H.K)
    (S : List (PhysLink D)) (a b : Fin H.K) : Prop :=
  H.parent a = some C ∧ H.parent b = some C ∧
    ∃ lk ∈ S, lk.weight ≤ H.c0 * H.height C ∧
      ((H.isAnc a (H.leaf lk.x) ∧ H.isAnc b (H.leaf lk.y)) ∨
       (H.isAnc b (H.leaf lk.x) ∧ H.isAnc a (H.leaf lk.y)))

private theorem childLinkStep_symm (H : OrderedHierarchy D) (C : Fin H.K)
    (S : List (PhysLink D)) {a b : Fin H.K} (h : ChildLinkStep H C S a b) :
    ChildLinkStep H C S b a := by
  obtain ⟨ha, hb, lk, hlk, hw, hor⟩ := h
  refine ⟨hb, ha, lk, hlk, hw, ?_⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

private theorem childLinkConn_symm (H : OrderedHierarchy D) (C : Fin H.K)
    (S : List (PhysLink D)) {a b : Fin H.K}
    (h : Relation.ReflTransGen (ChildLinkStep H C S) a b) :
    Relation.ReflTransGen (ChildLinkStep H C S) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (childLinkStep_symm H C S hstep) ih

private theorem childLinkConn_mono (H : OrderedHierarchy D) (C : Fin H.K)
    {S₁ S₂ : List (PhysLink D)} (hsub : ∀ lk ∈ S₁, lk ∈ S₂) {a b : Fin H.K}
    (h : Relation.ReflTransGen (ChildLinkStep H C S₁) a b) :
    Relation.ReflTransGen (ChildLinkStep H C S₂) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨ha, hb, lk, hlk, hw, hor⟩ := hstep
    exact Relation.ReflTransGen.tail ih ⟨ha, hb, lk, hsub lk hlk, hw, hor⟩

private theorem exists_crossing_childLink (H : OrderedHierarchy D) (C : Fin H.K)
    (S : List (PhysLink D)) {c1 c2 : Fin H.K}
    (hconn : Relation.ReflTransGen (ChildLinkStep H C H.links) c1 c2)
    (hnot : ¬ Relation.ReflTransGen (ChildLinkStep H C S) c1 c2) :
    ∃ a b : Fin H.K, ChildLinkStep H C H.links a b ∧
      ¬ Relation.ReflTransGen (ChildLinkStep H C S) a b := by
  induction hconn with
  | refl => exact absurd .refl hnot
  | @tail x y _ hxy ih =>
    by_cases hcx : Relation.ReflTransGen (ChildLinkStep H C S) c1 x
    · refine ⟨x, y, hxy, fun hxyS => hnot (Relation.ReflTransGen.trans hcx hxyS)⟩
    · exact ih hcx

/-- For any internal node `C` of an `OrderedHierarchy D`, extract a sublist of `H.links`
of length at most `deg(C)` that still connects all children of `C` using links of weight
at most `H.c0 * H.height C`. -/
private theorem exists_spanning_links_for_node (H : OrderedHierarchy D) (C : Fin H.K)
    (hC : H.isInternal C = true) :
    ∃ S : List (PhysLink D),
      (∀ lk ∈ S, lk ∈ H.links) ∧
      S.length ≤ (Finset.univ.filter fun c : Fin H.K => H.parent c = some C).card ∧
      ∀ c1 c2 : Fin H.K, H.parent c1 = some C → H.parent c2 = some C →
        Relation.ReflTransGen (ChildLinkStep H C S) c1 c2 := by
  classical
  let ch : Finset (Fin H.K) := Finset.univ.filter fun c => H.parent c = some C
  let comp (S : List (PhysLink D)) (c : Fin H.K) : Finset (Fin H.K) :=
    ch.filter fun d => Relation.ReflTransGen (ChildLinkStep H C S) c d
  let comps (S : List (PhysLink D)) : Finset (Finset (Fin H.K)) := ch.image (comp S)
  have hcomp_eq : ∀ (S : List (PhysLink D)) {x y : Fin H.K},
      Relation.ReflTransGen (ChildLinkStep H C S) x y → comp S x = comp S y := by
    intro S x y hxy
    ext d; simp only [comp, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hxd⟩; exact ⟨hd, Relation.ReflTransGen.trans (childLinkConn_symm H C S hxy) hxd⟩
    · rintro ⟨hd, hyd⟩; exact ⟨hd, Relation.ReflTransGen.trans hxy hyd⟩
  have haux : ∀ k (S : List (PhysLink D)),
      (∀ lk ∈ S, lk ∈ H.links) →
      (comps S).card ≤ k →
      ∃ S' : List (PhysLink D),
        (∀ lk ∈ S', lk ∈ H.links) ∧
        S'.length ≤ S.length + k ∧
        ∀ c1 c2 : Fin H.K, H.parent c1 = some C → H.parent c2 = some C →
          Relation.ReflTransGen (ChildLinkStep H C S') c1 c2 := by
    intro k
    induction k with
    | zero =>
      intro S hsub hcard
      refine ⟨S, hsub, by omega, fun c1 c2 hc1 _ => ?_⟩
      exfalso
      have hmem : comp S c1 ∈ comps S := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
      have hpos : 0 < (comps S).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    | succ k ih =>
      intro S hsub hcard
      by_cases hall : ∀ c1 c2 : Fin H.K, H.parent c1 = some C → H.parent c2 = some C →
          Relation.ReflTransGen (ChildLinkStep H C S) c1 c2
      · exact ⟨S, hsub, by omega, hall⟩
      · push Not at hall
        obtain ⟨c1, c2, hc1, hc2, hnot⟩ := hall
        have hconnH := H.children_connected C hC c1 c2 hc1 hc2
        obtain ⟨a, b, hstep, hnab⟩ := exists_crossing_childLink H C S hconnH hnot
        obtain ⟨haC, hbC, lk, hlkH, hwl, hor⟩ := hstep
        let S1 : List (PhysLink D) := lk :: S
        have hsub1 : ∀ x ∈ S1, x ∈ H.links := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hlkH
          · exact hsub x hx'
        have hS_sub_S1 : ∀ x ∈ S, x ∈ S1 := fun x hx => List.mem_cons_of_mem _ hx
        have hconn1_ab : Relation.ReflTransGen (ChildLinkStep H C S1) a b :=
          Relation.ReflTransGen.single ⟨haC, hbC, lk, List.mem_cons_self .., hwl, hor⟩
        let liftComp (B : Finset (Fin H.K)) : Finset (Fin H.K) :=
          ch.filter fun d => ∃ x ∈ B, Relation.ReflTransGen (ChildLinkStep H C S1) x d
        have hlift_eq : ∀ c ∈ ch, liftComp (comp S c) = comp S1 c := by
          intro c hc
          ext d; simp only [liftComp, comp, Finset.mem_filter]
          constructor
          · rintro ⟨hd, x, ⟨_, hcx⟩, hxd⟩
            exact ⟨hd, Relation.ReflTransGen.trans (childLinkConn_mono H C hS_sub_S1 hcx) hxd⟩
          · rintro ⟨hd, hcd⟩
            exact ⟨hd, c, ⟨hc, .refl⟩, hcd⟩
        have ha_ch : a ∈ ch := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩
        have hb_ch : b ∈ ch := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbC⟩
        have hne_ab : comp S a ≠ comp S b := by
          intro heq
          have hb_mem : b ∈ comp S b := Finset.mem_filter.mpr ⟨hb_ch, .refl⟩
          rw [← heq] at hb_mem
          exact hnab (Finset.mem_filter.mp hb_mem).2
        have hsub_img : comps S1 ⊆ ((comps S).erase (comp S b)).image liftComp := by
          intro B hB
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
          by_cases hcb : comp S c = comp S b
          · refine Finset.mem_image.mpr ⟨comp S a, ?_, ?_⟩
            · exact Finset.mem_erase.mpr ⟨hne_ab, Finset.mem_image_of_mem _ ha_ch⟩
            · rw [hlift_eq a ha_ch]
              have hcb_conn : Relation.ReflTransGen (ChildLinkStep H C S) c b := by
                have hb_in : b ∈ comp S b := Finset.mem_filter.mpr ⟨hb_ch, .refl⟩
                rw [← hcb] at hb_in
                exact (Finset.mem_filter.mp hb_in).2
              exact hcomp_eq S1 (Relation.ReflTransGen.trans hconn1_ab
                (childLinkConn_symm H C S1 (childLinkConn_mono H C hS_sub_S1 hcb_conn)))
          · refine Finset.mem_image.mpr ⟨comp S c, ?_, hlift_eq c hc⟩
            exact Finset.mem_erase.mpr ⟨hcb, Finset.mem_image_of_mem _ hc⟩
        have hcard_lt : (comps S1).card < (comps S).card := by
          have h1 : (comps S1).card ≤ ((comps S).erase (comp S b)).card :=
            (Finset.card_le_card hsub_img).trans Finset.card_image_le
          have hb_in : comp S b ∈ comps S := Finset.mem_image_of_mem _ hb_ch
          have h2 : ((comps S).erase (comp S b)).card + 1 = (comps S).card :=
            Finset.card_erase_add_one hb_in
          omega
        obtain ⟨S', hsub', hlen', hall'⟩ := ih S1 hsub1 (by omega)
        refine ⟨S', hsub', ?_, hall'⟩
        simp only [S1, List.length_cons] at hlen'
        omega
  have hcard0 : (comps []).card ≤ ch.card := Finset.card_image_le
  obtain ⟨S, hsub, hlen, hall⟩ := haux ch.card [] (fun _ h => by cases h) hcard0
  exact ⟨S, hsub, by simpa using hlen, hall⟩

/-- Replace `H.links` with a spanning subset of length `≤ H.K ≤ 2 * D.N`, preserving every
structural field of `H` definitionally. -/
noncomputable def pruneHierarchyLinks (H : OrderedHierarchy D) : OrderedHierarchy D :=
  let linksPerNode : Fin H.K → List (PhysLink D) := fun C =>
    if hC : H.isInternal C = true then
      (exists_spanning_links_for_node H C hC).choose
    else []
  let prunedLinks : List (PhysLink D) := (List.finRange H.K).flatMap linksPerNode
  { H with
    links := prunedLinks
    children_connected := fun C hC c1 c2 hc1 hc2 => by
      have hspec := (exists_spanning_links_for_node H C hC).choose_spec
      have hconn := hspec.2.2 c1 c2 hc1 hc2
      refine childLinkConn_mono H C ?_ hconn
      intro lk hlk
      refine List.mem_flatMap.mpr ⟨C, List.mem_finRange C, ?_⟩
      simp only [linksPerNode, hC, ↓reduceDIte]
      exact hlk }

theorem pruneHierarchyLinks_links_length_le (H : OrderedHierarchy D) :
    (pruneHierarchyLinks H).links.length ≤ 2 * D.N := by
  classical
  change ((List.finRange H.K).flatMap fun C =>
    if hC : H.isInternal C = true then (exists_spanning_links_for_node H C hC).choose else []).length ≤ 2 * D.N
  rw [List.length_flatMap]
  have hsum_list : ∀ (l : List (Fin H.K)) (f : Fin H.K → ℕ),
      l.Nodup → (l.map f).sum = ∑ u ∈ l.toFinset, f u := fun l f hl => (List.sum_toFinset _ hl).symm
  rw [hsum_list _ _ (List.nodup_finRange H.K)]
  have htoFin : (List.finRange H.K).toFinset = (Finset.univ : Finset (Fin H.K)) := by
    ext u; simp
  rw [htoFin]
  have hle_deg : (∑ C : Fin H.K,
      (if hC : H.isInternal C = true then (exists_spanning_links_for_node H C hC).choose else []).length) ≤
      ∑ C : Fin H.K, (Finset.univ.filter fun c : Fin H.K => H.parent c = some C).card := by
    apply Finset.sum_le_sum; intro C _
    split_ifs with hC
    · exact (exists_spanning_links_for_node H C hC).choose_spec.2.1
    · simp
  have hdeg_le_K : (∑ C : Fin H.K, (Finset.univ.filter fun c : Fin H.K => H.parent c = some C).card) ≤ H.K := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ c : Fin H.K, ∑ C : Fin H.K, (if H.parent c = some C then 1 else 0)
        ≤ ∑ _c : Fin H.K, 1 := by
          apply Finset.sum_le_sum; intro c _
          cases hp : H.parent c with
          | none => simp
          | some p =>
            have : (∑ C : Fin H.K, if some p = some C then 1 else 0) = 1 := by
              simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            exact le_of_eq this
      _ = H.K := by simp
  exact (hle_deg.trans hdeg_le_K).trans H.K_le_two_mul_N

theorem pruneHierarchyLinks_isExactAnc (H : OrderedHierarchy D) (hex : H.IsExactAnc) :
    (pruneHierarchyLinks H).IsExactAnc := hex

end PruneLinks

/-! ## Section 2: Extracting Minimum Emitted Distance per Physical Vertex -/

section ExtractMinEmitted

private noncomputable def wtMinComp (a b : WithTop ℝ) : Comp (WithTop ℝ) :=
  match a, b with
  | ⊤, y => Comp.emit .realCopy y
  | x, ⊤ => Comp.emit .realCopy x
  | (x : ℝ), (y : ℝ) =>
    Comp.bind (Comp.realLe x y) fun le =>
      if le then Comp.emit .realCopy (x : WithTop ℝ) else Comp.emit .realCopy (y : WithTop ℝ)

private theorem wtMinComp_val (a b : WithTop ℝ) : (wtMinComp a b).val = min a b := by
  cases a with
  | top => simp [wtMinComp]
  | coe x =>
    cases b with
    | top =>
      change (Comp.emit .realCopy (x : WithTop ℝ)).val = min (x : WithTop ℝ) ⊤
      simp
    | coe y =>
      unfold wtMinComp Comp.realLe
      simp only [Comp.bind_val', Comp.emit_val]
      by_cases h : x ≤ y
      · simp only [decide_eq_true h, ↓reduceIte, Comp.emit_val]
        exact (min_eq_left (WithTop.coe_le_coe.mpr h)).symm
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Comp.emit_val]
        exact (min_eq_right (WithTop.coe_le_coe.mpr (le_of_not_ge h))).symm

private theorem wtMinComp_cost_le (a b : WithTop ℝ) : (wtMinComp a b).cost ≤ 2 := by
  cases a with
  | top => simp [wtMinComp]
  | coe x =>
    cases b with
    | top =>
      change (Comp.emit .realCopy (x : WithTop ℝ)).cost ≤ 2
      simp
    | coe y =>
      unfold wtMinComp
      simp only [Comp.bind_cost', Comp.realLe_cost]
      split_ifs <;> simp

/-- Scan all states `x : Fin D.N` and take the minimum of `emitted x` for each physical vertex
`v : Fin phys.n`, costing `O(phys.n + D.N)` operations. -/
noncomputable def extractMinEmitted {phys : Multigraph} (D : StateGraph phys)
    (emitted : Fin D.N → WithTop ℝ) : Comp (Fin phys.n → WithTop ℝ) :=
  Comp.bind (Comp.emitN .arrayWrite phys.n (fun _ : Fin phys.n => (⊤ : WithTop ℝ))) fun arr0 =>
    Comp.foldlM
      (fun (arr : Fin phys.n → WithTop ℝ) (x : Fin D.N) =>
        let v := D.proj x
        Comp.bind (Comp.emit .arrayRead (arr v)) fun cur =>
        Comp.bind (Comp.emit .arrayRead (emitted x)) fun ex =>
        Comp.bind (wtMinComp cur ex) fun m =>
          Comp.emit .arrayWrite (Function.update arr v m))
      arr0 (List.finRange D.N)

theorem extractMinEmitted_spec {phys : Multigraph} (D : StateGraph phys)
    (emitted : Fin D.N → WithTop ℝ) :
    let res := (extractMinEmitted D emitted).val
    (∀ x : Fin D.N, res (D.proj x) ≤ emitted x) ∧
    (∀ (v : Fin phys.n) (c : WithTop ℝ),
      (∀ x : Fin D.N, D.proj x = v → c ≤ emitted x) → c ≤ res v) ∧
    (extractMinEmitted D emitted).cost ≤ phys.n + 10 * D.N + 1 := by
  let step : (Fin phys.n → WithTop ℝ) → Fin D.N → Comp (Fin phys.n → WithTop ℝ) :=
    fun arr x =>
      let v := D.proj x
      Comp.bind (Comp.emit .arrayRead (arr v)) fun cur =>
      Comp.bind (Comp.emit .arrayRead (emitted x)) fun ex =>
      Comp.bind (wtMinComp cur ex) fun m =>
        Comp.emit .arrayWrite (Function.update arr v m)
  have hfold : ∀ (ls : List (Fin D.N)) (arr : Fin phys.n → WithTop ℝ),
      let r := (Comp.foldlM step arr ls).val
      (∀ v, r v ≤ arr v) ∧
      (∀ x ∈ ls, r (D.proj x) ≤ emitted x) ∧
      (∀ v c, c ≤ arr v → (∀ x ∈ ls, D.proj x = v → c ≤ emitted x) → c ≤ r v) ∧
      (Comp.foldlM step arr ls).cost ≤ 10 * ls.length + 1 := by
    intro ls
    induction ls with
    | nil =>
      intro arr
      simp only [Comp.foldlM,Comp.bind_val',Comp.emit_val]
      exact ⟨fun _ => le_refl _, (fun _ h => by cases h), fun _ _ h _ => h, by simp [Comp.bind_cost',Comp.emit_cost]⟩
    | cons hd tl ih =>
      intro arr
      have hsv : (step arr hd).val = Function.update arr (D.proj hd) (min (arr (D.proj hd)) (emitted hd)) := by
        simp only [step, Comp.bind_val', Comp.emit_val, wtMinComp_val]
      have hsc : (step arr hd).cost ≤ 5 := by
        simp only [step, Comp.bind_cost', Comp.emit_val, Comp.emit_cost]
        have := wtMinComp_cost_le (arr (D.proj hd)) (emitted hd)
        omega
      have hrec := ih (step arr hd).val
      simp only [Comp.foldlM, Comp.bind_val', Comp.bind_cost', Comp.bindProduced_cost,Comp.bindProduced_val,Comp.emit_bindProduced_cost,
        Comp.emit_bindProduced_val,Comp.emit_cost,Comp.emit_val,List.length_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      rotate_left 3
      · have uniform : ∀acc x,(step acc x).cost≤5 :=by
          intro acc x
          simp only [step,Comp.bind_cost',Comp.emit_val,Comp.emit_cost]
          have bound:=wtMinComp_cost_le (acc (D.proj x)) (emitted x)
          omega
        have bound:=Comp.foldlM_cost_le step 5 uniform arr (hd::tl)
        simpa only [Comp.foldlM,Comp.bind_val',Comp.bind_cost',Comp.bindProduced_cost,
          Comp.bindProduced_val,Comp.emit_bindProduced_cost,Comp.emit_bindProduced_val,
          Comp.emit_cost,Comp.emit_val,List.length_cons] using bound
      · intro v
        refine (hrec.1 v).trans ?_
        rw [hsv]
        by_cases hv : v = D.proj hd
        · subst hv; rw [Function.update_self]; exact min_le_left _ _
        · rw [Function.update_of_ne hv]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · refine (hrec.1 (D.proj x)).trans ?_
          rw [hsv, Function.update_self]; exact min_le_right _ _
        · exact hrec.2.1 x htl
      · intro v c hc hall
        apply hrec.2.2.1 v c
        · rw [hsv]
          by_cases hv : v = D.proj hd
          · subst hv; rw [Function.update_self]
            exact le_min hc (hall hd (List.mem_cons_self ..) rfl)
          · rw [Function.update_of_ne hv]; exact hc
        · intro x hx hpx
          exact hall x (List.mem_cons_of_mem _ hx) hpx
  have hfin := hfold (List.finRange D.N) (fun _ => ⊤)
  unfold extractMinEmitted
  simp only [Comp.bind_val', Comp.bind_cost', Comp.emitN_val, Comp.emitN_cost]
  refine ⟨fun x => hfin.2.1 x (List.mem_finRange x),
    fun v c hc => hfin.2.2.1 v c le_top (fun x _ hpx => hc x hpx), ?_⟩
  have hlen : (List.finRange D.N).length = D.N := List.length_finRange
  have hcost : (Comp.foldlM step (fun _ => ⊤) (List.finRange D.N)).cost ≤ 10 * D.N + 1 := by
    simpa [hlen] using hfin.2.2.2
  change phys.n + (Comp.foldlM step (fun _ => ⊤) (List.finRange D.N)).cost ≤ phys.n + 10 * D.N + 1
  omega

/-- Extract finite real distances from `extractMinEmitted`, paying `O(phys.n + D.N)` ops. -/
noncomputable def extractRealDist {phys : Multigraph} (D : StateGraph phys)
    (emitted : Fin D.N → WithTop ℝ) : Comp (Fin phys.n → ℝ) :=
  Comp.bind (extractMinEmitted D emitted) fun wtDist =>
    Comp.emitN .realCopy phys.n (fun v => (wtDist v).untopD 0)

theorem extractRealDist_cost_le {phys : Multigraph} (D : StateGraph phys)
    (emitted : Fin D.N → WithTop ℝ) :
    (extractRealDist D emitted).cost ≤ 2 * phys.n + 10 * D.N + 1 := by
  unfold extractRealDist
  simp only [Comp.bind_cost', Comp.emitN_cost]
  have := (extractMinEmitted_spec D emitted).2.2
  omega

theorem extractRealDist_exact_of_bounds {G : PosGraph} (s : Fin G.n)
    (D : StateGraph G.toMultigraph) (emitted : Fin D.N → WithTop ℝ)
    (hno_under : ∀ x : Fin D.N, G.toMultigraph.dist s (D.proj x) ≤ emitted x)
    (hrealized : ∀ v : Fin G.n, ∃ y : Fin D.N, D.proj y = v ∧ emitted y = G.toMultigraph.dist s v) :
    ∀ v : Fin G.n, ((extractRealDist D emitted).val v : WithTop ℝ) = G.toMultigraph.dist s v := by
  intro v
  unfold extractRealDist
  simp only [Comp.bind_val', Comp.emitN_val]
  have hspec := extractMinEmitted_spec D emitted
  set wtDist := (extractMinEmitted D emitted).val
  have hwt_eq : wtDist v = G.toMultigraph.dist s v := by
    apply le_antisymm
    · obtain ⟨y, hyv, hyem⟩ := hrealized v
      calc wtDist v = wtDist (D.proj y) := by rw [hyv]
        _ ≤ emitted y := hspec.1 y
        _ = G.toMultigraph.dist s v := hyem
    · exact hspec.2.1 v (G.toMultigraph.dist s v) (fun x hxv => hxv ▸ hno_under x)
  obtain ⟨d, hd, _, _, _⟩ := G.toMultigraph.dist_eq_coe_of_reachable (G.connected s v)
  rw [hwt_eq, hd]; rfl

end ExtractMinEmitted

/-! ## Section 3: Seeding the Outer Hierarchy and Base Branches -/

section SeedingAndBaseBranches

/-- Build the seeded outer hierarchy from `outerRes` (with pruned links) and source `sc`. -/
noncomputable def mkOuterSeeded {Gc : PosGraph} (sc : Fin Gc.n)
    (outerRes : OuterHierarchyResult Gc) : SeededOrderedHierarchy outerRes.D_out where
  toOrderedHierarchy := pruneHierarchyLinks outerRes.H_out
  sources := [(sc, 0)]
  initOffer := fun x => if x = outerRes.nativeEntry sc then (0 : WithTop ℝ) else ⊤
  init_feasible := fun x => by
    split_ifs with hx
    · rw [hx, outerRes.nativeEntry_proj sc, targetDist_single, Gc.toMultigraph.dist_self]
      rfl
    · exact le_top

theorem mkOuterSeeded_exists_protected {Gc : PosGraph} (sc : Fin Gc.n)
    (outerRes : OuterHierarchyResult Gc) (v : Fin Gc.n) :
    ∃ y : Fin outerRes.D_out.N, outerRes.D_out.proj y = v ∧
      (mkOuterSeeded sc outerRes).Protected y := by
  obtain ⟨d, hd, _, ⟨p, hp⟩, hmin⟩ := Gc.toMultigraph.dist_eq_coe_of_reachable (Gc.connected sc v)
  have hgeo : ∀ q : Gc.toMultigraph.Walk sc v, p.len ≤ q.len := fun q => by rw [hp]; exact hmin q
  obtain ⟨y, hyv, w, hwlen⟩ := outerRes.geodesic_realized sc v p hgeo
  refine ⟨y, hyv, ⟨{
    start := outerRes.nativeEntry sc
    walk := w
    startVal := 0
    init_eq := by simp [mkOuterSeeded]
    tight := by
      simp only [mkOuterSeeded, zero_add, hwlen, hp, hyv, targetDist_single, hd] }⟩⟩

noncomputable def singletonBranch (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) : Comp (G.SSSPOutput s) :=
  restoreSSSPOutput G s zc (fun _ => 0)

theorem singletonBranch_correct (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) (h1 : zc.Gc.n = 1) :
    (singletonBranch G s zc).val.IsCorrect := by
  apply restoreSSSPOutput_correct G s zc (fun _ => 0)
  intro c
  have hcs : c = zc.sc := Fin.ext (by have := c.isLt; have := zc.sc.isLt; omega)
  rw [hcs, zc.Gc.toMultigraph.dist_self]

noncomputable def boundedBranch (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) : Comp (G.SSSPOutput s) :=
  Comp.bind (dijkstraDense zc.Gc.toMultigraph zc.sc) fun dres =>
    Comp.bind (Comp.emitN .realCopy zc.Gc.n (fun c => (dres.distOut c).untopD 0)) fun distC =>
      restoreSSSPOutput G s zc distC

theorem boundedBranch_correct (G : Multigraph) (s : Fin G.n)
    (zc : ZeroContracted G s) :
    (boundedBranch G s zc).val.IsCorrect := by
  unfold boundedBranch
  simp only [Comp.bind_val', Comp.emitN_val]
  apply restoreSSSPOutput_correct
  intro c
  have hd := (dijkstraDense_correct zc.Gc.toMultigraph zc.sc).1 c
  obtain ⟨d, hdeq, _, _, _⟩ := zc.Gc.toMultigraph.dist_eq_coe_of_reachable (zc.Gc.connected zc.sc c)
  rw [hd, hdeq]; rfl

end SeedingAndBaseBranches

end SSSP.Outer
