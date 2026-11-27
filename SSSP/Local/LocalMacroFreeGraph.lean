import SSSP.Local.StateGraph
import SSSP.Outer.BottleneckPropagation
import SSSP.Primitives.WeightedAdjacency

/-! Weighted local propagation graphs built from supplied retained arc arrays.
No reachability predicate or minimum-bottleneck value is evaluated by a builder. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical

abbrev RadialArcRecord {G : PosGraph} (P : RadialParams G) :=
  StateVertex P × StateVertex P × ArcKind G.m

noncomputable def filterRadialMacroFreeArcs {G : PosGraph} {P : RadialParams G} :
    List (RadialArcRecord P) → Comp (List (RadialArcRecord P))
  | [] => Comp.pure []
  | r::rs =>
      Comp.bind (Comp.emit .arrayRead r.2.2.isMacro) fun macroFlag =>
      Comp.bind (Comp.emit .branch macroFlag) fun macroFlag =>
        if macroFlag then filterRadialMacroFreeArcs rs else
          Comp.bind (filterRadialMacroFreeArcs rs) fun tail =>
            Comp.emit .arrayWrite (r::tail)

@[simp] theorem filterRadialMacroFreeArcs_val {G : PosGraph} {P : RadialParams G}
    (arcs : List (RadialArcRecord P)) :
    (filterRadialMacroFreeArcs arcs).val = arcs.filter (fun r => !r.2.2.isMacro) := by
  induction arcs with
  | nil => rfl
  | cons r arcs ih =>
      simp only [filterRadialMacroFreeArcs, Comp.bind_val', Comp.emit_val]
      cases h : r.2.2.isMacro <;> simp [h, ih, Comp.bind_val', Comp.emit_val]

theorem filterRadialMacroFreeArcs_cost {G : PosGraph} {P : RadialParams G}
    (arcs : List (RadialArcRecord P)) :
    (filterRadialMacroFreeArcs arcs).cost ≤ 3 * arcs.length := by
  induction arcs with
  | nil => simp [filterRadialMacroFreeArcs, Comp.pure_cost]
  | cons r arcs ih =>
      simp only [filterRadialMacroFreeArcs, Comp.bind_cost', Comp.emit_cost, Comp.emit_val]
      cases r.2.2.isMacro <;> simp [Comp.bind_cost', Comp.emit_cost, Comp.pure_cost] <;> omega

noncomputable def buildRadialMacroFreeGraph {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P)) :
    Comp WeightedDigraph :=
  Comp.bind (filterRadialMacroFreeArcs arcs) fun retained =>
    buildWeightedGraph (fun r => index r.1) (fun r => index r.2.1)
      (fun r => P.arcLen r.2.2) retained (fun r _ => P.arcLen_nonneg r.2.2)

noncomputable abbrev radialMacroFreeGraph {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P)) :=
  (buildRadialMacroFreeGraph P index arcs).val

theorem buildRadialMacroFreeGraph_cost {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P)) :
    (buildRadialMacroFreeGraph P index arcs).cost ≤ n + 8 * arcs.length := by
  have hf := filterRadialMacroFreeArcs_cost arcs
  have hl : (filterRadialMacroFreeArcs arcs).val.length ≤ arcs.length := by
    rw [filterRadialMacroFreeArcs_val]
    exact List.length_filter_le _ _
  simp only [buildRadialMacroFreeGraph, Comp.bind_cost', buildWeightedGraph_cost]
  omega

theorem radialMacroFreeGraph_mem {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
    (x y : StateVertex P) (w : ℝ) :
    (index y,w) ∈ (radialMacroFreeGraph P index arcs).adj (index x) ↔
      ∃ k, P.HasArc x y k ∧ k.isMacro = false ∧ w = P.arcLen k := by
  change (index y,w) ∈ (buildWeightedGraph
    (fun r : RadialArcRecord P => index r.1) (fun r => index r.2.1)
    (fun r => P.arcLen r.2.2) (filterRadialMacroFreeArcs arcs).val
    (fun r _ => P.arcLen_nonneg r.2.2)).val.adj (index x) ↔ _
  rw [buildWeightedGraph_mem, filterRadialMacroFreeArcs_val]
  constructor
  · rintro ⟨⟨a,b,k⟩,hr,ha,hb,hw⟩
    have hax := index.injective ha
    have hby := index.injective hb
    dsimp only at hax hby hw hr
    subst a
    subst b
    obtain ⟨hm,hfree⟩ := List.mem_filter.mp hr
    exact ⟨k,(harcs x y k).mp hm,by simpa using hfree,hw.symm⟩
  · rintro ⟨k,ha,hfree,hw⟩
    exact ⟨(x,y,k),List.mem_filter.mpr ⟨(harcs x y k).mpr ha,by simp [hfree]⟩,
      rfl,rfl,hw.symm⟩

theorem radialMacroFreeWalk_lift {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
    {x y : StateVertex P} (p : P.StateWalk x y) (hfree : p.isMacroFree) :
    ∃ q : (radialMacroFreeGraph P index arcs).Walk (index x) (index y),
      ∀ a : WithTop ℝ, 0 ≤ a → carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction p with
  | nil x =>
      refine ⟨WeightedDigraph.Walk.nil _,?_⟩
      intro a ha
      simpa only [carryBottleneck, RadialParams.StateWalk.maxArcLen, WithTop.coe_zero]
        using (max_eq_left ha).symm
  | @cons x mid y k hk rest ih =>
      obtain ⟨q,hq⟩ := ih hfree.2
      refine ⟨WeightedDigraph.Walk.cons (P.arcLen k)
        ((radialMacroFreeGraph_mem P index arcs harcs x mid _).mpr ⟨k,hk,hfree.1,rfl⟩) q,?_⟩
      intro a ha
      simp only [carryBottleneck]
      rw [hq _ (ha.trans (le_max_left _ _))]
      simp only [RadialParams.StateWalk.maxArcLen, WithTop.coe_max, max_assoc]

theorem radialMacroFreeWalk_project {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
    {i j : Fin n} (q : (radialMacroFreeGraph P index arcs).Walk i j) :
    ∃ p : P.StateWalk (index.symm i) (index.symm j), p.isMacroFree ∧
      ∀ a : WithTop ℝ, 0 ≤ a → carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction q using @WeightedDigraph.Walk.rec (radialMacroFreeGraph P index arcs) with
  | nil i =>
      refine ⟨.nil _,trivial,?_⟩
      intro a ha
      simpa only [carryBottleneck, RadialParams.StateWalk.maxArcLen, WithTop.coe_zero]
        using (max_eq_left ha).symm
  | @cons i mid j w hm rest ih =>
      have hm' := (radialMacroFreeGraph_mem P index arcs harcs (index.symm i)
        (index.symm mid) w).mp (by
          exact Eq.mpr (congrArg₂ (fun (a b : Fin n) =>
            (b,w) ∈ (radialMacroFreeGraph P index arcs).adj a)
            (index.apply_symm_apply i) (index.apply_symm_apply mid)) hm)
      obtain ⟨k,hk,hfree,hw⟩ := hm'
      obtain ⟨p,hp,hcarry⟩ := ih
      refine ⟨.cons k hk p,⟨hfree,hp⟩,?_⟩
      intro a ha
      simp only [carryBottleneck]
      rw [hcarry _ (ha.trans (le_max_left _ _)), hw]
      simp only [RadialParams.StateWalk.maxArcLen, WithTop.coe_max, max_assoc]

noncomputable def buildRadialReverseMacroFreeGraph {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P)) :
    Comp WeightedDigraph :=
  Comp.bind (filterRadialMacroFreeArcs arcs) fun retained =>
    buildWeightedGraph (fun r => index r.2.1) (fun r => index r.1)
      (fun r => P.arcLen r.2.2) retained (fun r _ => P.arcLen_nonneg r.2.2)

noncomputable abbrev radialReverseMacroFreeGraph {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P)) :=
  (buildRadialReverseMacroFreeGraph P index arcs).val

theorem buildRadialReverseMacroFreeGraph_cost {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P)) :
    (buildRadialReverseMacroFreeGraph P index arcs).cost ≤ n + 8 * arcs.length := by
  have hf := filterRadialMacroFreeArcs_cost arcs
  have hl : (filterRadialMacroFreeArcs arcs).val.length ≤ arcs.length := by
    rw [filterRadialMacroFreeArcs_val]
    exact List.length_filter_le _ _
  simp only [buildRadialReverseMacroFreeGraph, Comp.bind_cost', buildWeightedGraph_cost]
  omega

theorem radialReverseMacroFreeGraph_mem {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
    (x y : StateVertex P) (w : ℝ) :
    (index y,w) ∈ (radialReverseMacroFreeGraph P index arcs).adj (index x) ↔
      ∃ k, P.HasArc y x k ∧ k.isMacro = false ∧ w = P.arcLen k := by
  change (index y,w) ∈ (buildWeightedGraph
    (fun r : RadialArcRecord P => index r.2.1) (fun r => index r.1)
    (fun r => P.arcLen r.2.2) (filterRadialMacroFreeArcs arcs).val
    (fun r _ => P.arcLen_nonneg r.2.2)).val.adj (index x) ↔ _
  rw [buildWeightedGraph_mem, filterRadialMacroFreeArcs_val]
  constructor
  · rintro ⟨⟨a,b,k⟩,hr,hb,ha,hw⟩
    have hax := index.injective ha
    have hby := index.injective hb
    dsimp only at hax hby hw hr
    subst a
    subst b
    obtain ⟨hm,hfree⟩ := List.mem_filter.mp hr
    exact ⟨k,(harcs y x k).mp hm,by simpa using hfree,hw.symm⟩
  · rintro ⟨k,ha,hfree,hw⟩
    exact ⟨(y,x,k),List.mem_filter.mpr ⟨(harcs y x k).mpr ha,by simp [hfree]⟩,
      rfl,rfl,hw.symm⟩

theorem radialMacroFreeWalk_reverse_lift {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
    {x y : StateVertex P} (p : P.StateWalk x y) (hfree : p.isMacroFree) :
    ∃ q : (radialReverseMacroFreeGraph P index arcs).Walk (index y) (index x),
      ∀ a : WithTop ℝ, 0 ≤ a → carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction p with
  | nil x =>
      refine ⟨WeightedDigraph.Walk.nil _,?_⟩
      intro a ha
      simpa only [carryBottleneck, RadialParams.StateWalk.maxArcLen, WithTop.coe_zero]
        using (max_eq_left ha).symm
  | @cons x mid y k hk rest ih =>
      obtain ⟨q,hq⟩ := ih hfree.2
      let edge : (radialReverseMacroFreeGraph P index arcs).Walk (index mid) (index x) :=
        .cons (P.arcLen k)
          ((radialReverseMacroFreeGraph_mem P index arcs harcs mid x _).mpr ⟨k,hk,hfree.1,rfl⟩)
          (.nil _)
      refine ⟨appendWeightedWalk q edge,?_⟩
      intro a ha
      calc
        _ = carryBottleneck edge (carryBottleneck q a) := carryBottleneck_append q edge a
        _ = carryBottleneck edge (max a (rest.maxArcLen : WithTop ℝ)) :=
          congrArg (fun t => carryBottleneck edge t) (hq a ha)
        _ = _ := by
          change max (max a (rest.maxArcLen : WithTop ℝ)) (P.arcLen k : WithTop ℝ) = _
          simp only [RadialParams.StateWalk.maxArcLen, WithTop.coe_max, max_assoc, max_comm, max_left_comm]

theorem radialReverseMacroFreeWalk_project {G : PosGraph} (P : RadialParams G)
    {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (RadialArcRecord P))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)
    {i j : Fin n} (q : (radialReverseMacroFreeGraph P index arcs).Walk i j) :
    ∃ p : P.StateWalk (index.symm j) (index.symm i), p.isMacroFree ∧
      ∀ a : WithTop ℝ, 0 ≤ a → carryBottleneck q a = max a (p.maxArcLen : WithTop ℝ) := by
  induction q using @WeightedDigraph.Walk.rec (radialReverseMacroFreeGraph P index arcs) with
  | nil i =>
      refine ⟨.nil _,trivial,?_⟩
      intro a ha
      simpa only [carryBottleneck, RadialParams.StateWalk.maxArcLen, WithTop.coe_zero]
        using (max_eq_left ha).symm
  | @cons i mid j w hm rest ih =>
      have hm' := (radialReverseMacroFreeGraph_mem P index arcs harcs (index.symm i)
        (index.symm mid) w).mp (by
          exact Eq.mpr (congrArg₂ (fun (a b : Fin n) =>
            (b,w) ∈ (radialReverseMacroFreeGraph P index arcs).adj a)
            (index.apply_symm_apply i) (index.apply_symm_apply mid)) hm)
      obtain ⟨k,hk,hfree,hw⟩ := hm'
      obtain ⟨p,hp,hcarry⟩ := ih
      let tail : P.StateWalk (index.symm mid) (index.symm i) := .cons k hk (.nil _)
      refine ⟨p.append tail,(RadialParams.StateWalk.isMacroFree_append p tail).mpr
        ⟨hp,⟨hfree,trivial⟩⟩,?_⟩
      intro a ha
      simp only [carryBottleneck]
      rw [hcarry _ (ha.trans (le_max_left _ _)), hw]
      simp only [RadialParams.StateWalk.maxArcLen_append, tail,
        RadialParams.StateWalk.maxArcLen, WithTop.coe_max, WithTop.coe_zero]
      have hn : (0 : WithTop ℝ) ≤ (P.arcLen k : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (P.arcLen_nonneg k)
      rw [max_eq_left hn]
      simp only [max_assoc, max_comm, max_left_comm]

end SSSP.Local
