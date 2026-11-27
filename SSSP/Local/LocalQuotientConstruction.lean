import SSSP.Local.ThresholdComponents
import SSSP.Primitives.DirectedAdjacency

/-! Actual macro-free block quotient construction from retained state arcs and
the supplied block-label array. Semantic reachability is used only in proofs. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical

variable {G : PosGraph} (P : RadialParams G)

abbrev LocalQuotientArcRecord := StateVertex P × StateVertex P × ArcKind G.m

noncomputable def filterLocalQuotientArcs {b : ℕ}
    (block : StateVertex P → Fin b) :
    List (LocalQuotientArcRecord P) → Comp (List (LocalQuotientArcRecord P))
  | [] => Comp.pure []
  | r :: rs =>
      Comp.bind (Comp.emit .arrayRead r.2.2.isMacro) fun macroFlag =>
      if macroFlag then filterLocalQuotientArcs block rs else
      Comp.bind (Comp.emit .arrayRead (block r.1)) fun src =>
      Comp.bind (Comp.emit .arrayRead (block r.2.1)) fun dst =>
      Comp.bind (Comp.emit .wordCmp (decide (src ≠ dst))) fun keep =>
      if keep then
        Comp.bind (Comp.emit .arrayWrite r) fun actual =>
        Comp.bind (filterLocalQuotientArcs block rs) fun tail =>
          Comp.pure (actual :: tail)
      else filterLocalQuotientArcs block rs

theorem filterLocalQuotientArcs_val {b : ℕ} (block : StateVertex P → Fin b)
    (arcs : List (LocalQuotientArcRecord P)) :
    (filterLocalQuotientArcs P block arcs).val = arcs.filter
      (fun r => decide (r.2.2.isMacro = false ∧ block r.1 ≠ block r.2.1)) := by
  induction arcs with
  | nil => rfl
  | cons r rest ih =>
      simp only [filterLocalQuotientArcs,Comp.bind_val',Comp.emit_val]
      cases h : r.2.2.isMacro <;> by_cases he : block r.1 = block r.2.1 <;>
        simp [h,he,ih,Comp.bind_val',Comp.emit_val]

theorem filterLocalQuotientArcs_cost {b : ℕ} (block : StateVertex P → Fin b)
    (arcs : List (LocalQuotientArcRecord P)) :
    (filterLocalQuotientArcs P block arcs).cost ≤ 5 * arcs.length := by
  induction arcs with
  | nil => simp [filterLocalQuotientArcs]
  | cons r rest ih =>
      simp only [filterLocalQuotientArcs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      cases r.2.2.isMacro <;> by_cases he : block r.1 = block r.2.1 <;>
        simp [he,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost] <;> omega

noncomputable def buildLocalQuotient {b : ℕ} (block : StateVertex P → Fin b)
    (arcs : List (LocalQuotientArcRecord P)) (reverse : Bool := false) : Comp Digraph :=
  Comp.bind (filterLocalQuotientArcs P block arcs) fun actual =>
    if reverse then buildDirectedGraph (fun r => block r.2.1) (fun r => block r.1) actual
    else buildDirectedGraph (fun r => block r.1) (fun r => block r.2.1) actual

theorem buildLocalQuotient_cost {b : ℕ} (block : StateVertex P → Fin b)
    (arcs : List (LocalQuotientArcRecord P)) (reverse : Bool) :
    (buildLocalQuotient P block arcs reverse).cost ≤ b + 9 * arcs.length := by
  have hf := filterLocalQuotientArcs_cost P block arcs
  have hl : (filterLocalQuotientArcs P block arcs).val.length ≤ arcs.length := by
    rw [filterLocalQuotientArcs_val]
    exact List.length_filter_le _ _
  unfold buildLocalQuotient
  simp only [Comp.bind_cost']
  cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,buildDirectedGraph_cost] <;> omega

variable (block : StateVertex P → Fin P.numBlocks)
    (hblock : ∀ x, block x = P.blockOf x)
    (arcs : List (LocalQuotientArcRecord P))
    (harcs : ∀ x y k, (x,y,k) ∈ arcs ↔ P.HasArc x y k)

include hblock harcs in
theorem buildLocalQuotient_adj (B C : Fin P.numBlocks) :
    C ∈ (buildLocalQuotient P block arcs false).val.adj B ↔
      C ∈ P.blockQuotientDigraph.adj B := by
  change C ∈ (buildDirectedAdjacency (fun r : LocalQuotientArcRecord P => block r.1)
    (fun r => block r.2.1) (filterLocalQuotientArcs P block arcs).val).val B ↔ _
  rw [buildDirectedAdjacency_mem,filterLocalQuotientArcs_val,P.mem_blockQuotient_adj_iff]
  constructor
  · rintro ⟨⟨x,y,k⟩,hr,hx,hy⟩
    obtain ⟨ha,hfilter⟩ := List.mem_filter.mp hr
    have hf := of_decide_eq_true hfilter
    simp only [hblock] at hx hy hf
    exact ⟨by simpa only [hx,hy] using hf.2,x,y,k,hx,hy,(harcs x y k).mp ha,hf.1⟩
  · rintro ⟨hne,x,y,k,hx,hy,ha,hm⟩
    refine ⟨(x,y,k),List.mem_filter.mpr ⟨(harcs x y k).mpr ha,?_⟩,?_,?_⟩
    · apply decide_eq_true
      exact ⟨hm,by simpa only [hblock,hx,hy] using hne⟩
    · exact (hblock x).trans hx
    · exact (hblock y).trans hy

noncomputable def localQuotientWalkToPaper :
    ∀ {B C : Fin P.numBlocks}, (buildLocalQuotient P block arcs false).val.Walk B C →
      P.blockQuotientDigraph.Walk B C
  | _,_,.nil x => @Digraph.Walk.nil P.blockQuotientDigraph x
  | _,_,.cons edge rest =>
      .cons ((buildLocalQuotient_adj P block hblock arcs harcs _ _).mp edge)
        (localQuotientWalkToPaper rest)

noncomputable def paperWalkToLocalQuotient :
    ∀ {B C : Fin P.numBlocks}, P.blockQuotientDigraph.Walk B C →
      (buildLocalQuotient P block arcs false).val.Walk B C
  | _,_,.nil x => @Digraph.Walk.nil (buildLocalQuotient P block arcs false).val x
  | _,_,.cons edge rest =>
      .cons ((buildLocalQuotient_adj P block hblock arcs harcs _ _).mpr edge)
        (paperWalkToLocalQuotient rest)

theorem localQuotientWalkToPaper_edges {B C : Fin P.numBlocks}
    (walk : (buildLocalQuotient P block arcs false).val.Walk B C) :
    (localQuotientWalkToPaper P block hblock arcs harcs walk).edges = walk.edges := by
  induction walk using @Digraph.Walk.rec (buildLocalQuotient P block arcs false).val with
  | nil => rfl
  | cons edge rest ih => simp only [localQuotientWalkToPaper,Digraph.Walk.edges,ih]

include hblock harcs in
theorem buildLocalQuotient_isDAG : (buildLocalQuotient P block arcs false).val.IsDAG := by
  intro vertex walk
  exact (localQuotientWalkToPaper_edges P block hblock arcs harcs walk).symm.trans
    (P.blockQuotient_isDAG vertex (localQuotientWalkToPaper P block hblock arcs harcs walk))

include hblock harcs in
theorem buildLocalQuotient_reachable (B C : Fin P.numBlocks) :
    (buildLocalQuotient P block arcs false).val.Reachable B C ↔
      P.blockQuotientDigraph.Reachable B C := by
  constructor
  · rintro ⟨walk⟩
    exact ⟨localQuotientWalkToPaper P block hblock arcs harcs walk⟩
  · rintro ⟨walk⟩
    exact ⟨paperWalkToLocalQuotient P block hblock arcs harcs walk⟩

theorem radialMacroFreeReachable_trans {x y z : StateVertex P}
    (hxy : MacroFreeReachable P x y) (hyz : MacroFreeReachable P y z) :
    MacroFreeReachable P x z := by
  obtain ⟨p,hp⟩ := hxy
  obtain ⟨q,hq⟩ := hyz
  exact ⟨p.append q,(p.isMacroFree_append q).mpr ⟨hp,hq⟩⟩

theorem sameBlock_radialMacroFreeReachable {x y : StateVertex P} (h : P.InSameBlock x y) :
    MacroFreeReachable P x y := by
  induction h with
  | refl => exact ⟨.nil _,trivial⟩
  | tail _ hstep ih =>
      obtain ⟨e,he⟩ := hstep
      apply radialMacroFreeReachable_trans P ih
      exact ⟨.cons (.intrastate e) he (.nil _),⟨rfl,trivial⟩⟩

theorem radialMacroFreeReachable_quotient {x y : StateVertex P}
    (h : MacroFreeReachable P x y) :
    P.blockQuotientDigraph.Reachable (P.blockOf x) (P.blockOf y) := by
  obtain ⟨walk,hm⟩ := h
  induction walk with
  | nil => exact ⟨.nil _⟩
  | @cons x y z kind edge rest ih =>
      obtain ⟨q⟩ := ih hm.2
      by_cases heq : P.blockOf x = P.blockOf y
      · rw [heq]
        exact ⟨q⟩
      · exact ⟨.cons ((P.mem_blockQuotient_adj_iff _ _).mpr
          ⟨heq,x,y,kind,rfl,rfl,edge,hm.1⟩) q⟩

theorem radialQuotient_walk_lift {B C : Fin P.numBlocks}
    (walk : P.blockQuotientDigraph.Walk B C) :
    ∀ (x y : StateVertex P), P.blockOf x = B → P.blockOf y = C →
      MacroFreeReachable P x y := by
  induction walk using @Digraph.Walk.rec P.blockQuotientDigraph with
  | nil =>
      intro x y hx hy
      exact sameBlock_radialMacroFreeReachable P ((P.blockOf_eq_iff x y).mp (hx.trans hy.symm))
  | @cons B C E edge rest ih =>
      intro x y hx hy
      obtain ⟨_,a,c,kind,ha,hc,harc,hm⟩ := (P.mem_blockQuotient_adj_iff B C).mp edge
      have hxa := sameBlock_radialMacroFreeReachable P ((P.blockOf_eq_iff x a).mp (hx.trans ha.symm))
      obtain ⟨q,hq⟩ := ih c y hc hy
      exact radialMacroFreeReachable_trans P hxa ⟨.cons kind harc q,⟨hm,hq⟩⟩

theorem radialQuotient_reachable_iff (x y : StateVertex P) :
    P.blockQuotientDigraph.Reachable (P.blockOf x) (P.blockOf y) ↔
      MacroFreeReachable P x y := by
  constructor
  · rintro ⟨walk⟩
    exact radialQuotient_walk_lift P walk x y rfl rfl
  · exact radialMacroFreeReachable_quotient P

include hblock harcs in
theorem buildLocalQuotient_macroFreeReachable (x y : StateVertex P) :
    (buildLocalQuotient P block arcs false).val.Reachable (block x) (block y) ↔
      MacroFreeReachable P x y := by
  rw [hblock,hblock,buildLocalQuotient_reachable P block hblock arcs harcs]
  exact radialQuotient_reachable_iff P x y

include hblock harcs in
theorem buildLocalReverseQuotient_adj (B C : Fin P.numBlocks) :
    C ∈ (buildLocalQuotient P block arcs true).val.adj B ↔
      B ∈ P.blockQuotientDigraph.adj C := by
  change C ∈ (buildDirectedAdjacency (fun r : LocalQuotientArcRecord P => block r.2.1)
    (fun r => block r.1) (filterLocalQuotientArcs P block arcs).val).val B ↔ _
  rw [buildDirectedAdjacency_mem,filterLocalQuotientArcs_val,P.mem_blockQuotient_adj_iff]
  constructor
  · rintro ⟨⟨x,y,k⟩,hr,hy,hx⟩
    obtain ⟨ha,hfilter⟩ := List.mem_filter.mp hr
    have hf := of_decide_eq_true hfilter
    simp only [hblock] at hx hy hf
    exact ⟨by simpa only [hx,hy] using hf.2,x,y,k,hx,hy,(harcs x y k).mp ha,hf.1⟩
  · rintro ⟨hne,x,y,k,hx,hy,ha,hm⟩
    refine ⟨(x,y,k),List.mem_filter.mpr ⟨(harcs x y k).mpr ha,?_⟩,?_,?_⟩
    · apply decide_eq_true
      exact ⟨hm,by simpa only [hblock,hx,hy] using hne⟩
    · exact (hblock y).trans hy
    · exact (hblock x).trans hx

private theorem localQuotient_edges_append {Q : Digraph} {x y z : Fin Q.k}
    (p : Q.Walk x y) (q : Q.Walk y z) : (p.append q).edges = p.edges + q.edges := by
  induction p with
  | nil => simp [Digraph.Walk.append,Digraph.Walk.edges]
  | cons edge rest ih => simp [Digraph.Walk.append,Digraph.Walk.edges,ih,Nat.add_assoc,Nat.add_comm]

noncomputable def localReverseQuotientWalkToPaper :
    ∀ {B C : Fin P.numBlocks}, (buildLocalQuotient P block arcs true).val.Walk B C →
      P.blockQuotientDigraph.Walk C B
  | _,_,.nil x => @Digraph.Walk.nil P.blockQuotientDigraph x
  | _,_,@Digraph.Walk.cons _ x y z edge rest =>
      (localReverseQuotientWalkToPaper rest).append
        (.cons ((buildLocalReverseQuotient_adj P block hblock arcs harcs x y).mp edge)
          (@Digraph.Walk.nil P.blockQuotientDigraph x))

noncomputable def paperWalkToLocalReverseQuotient :
    ∀ {B C : Fin P.numBlocks}, P.blockQuotientDigraph.Walk B C →
      (buildLocalQuotient P block arcs true).val.Walk C B
  | _,_,.nil x => @Digraph.Walk.nil (buildLocalQuotient P block arcs true).val x
  | _,_,@Digraph.Walk.cons _ x y z edge rest =>
      (paperWalkToLocalReverseQuotient rest).append
        (.cons ((buildLocalReverseQuotient_adj P block hblock arcs harcs y x).mpr edge)
          (@Digraph.Walk.nil (buildLocalQuotient P block arcs true).val x))

theorem localReverseQuotientWalkToPaper_edges {B C : Fin P.numBlocks}
    (walk : (buildLocalQuotient P block arcs true).val.Walk B C) :
    (localReverseQuotientWalkToPaper P block hblock arcs harcs walk).edges = walk.edges := by
  induction walk using @Digraph.Walk.rec (buildLocalQuotient P block arcs true).val with
  | nil => rfl
  | @cons x y z edge rest ih =>
      exact (localQuotient_edges_append
        (localReverseQuotientWalkToPaper P block hblock arcs harcs rest)
        (@Digraph.Walk.cons P.blockQuotientDigraph y x x
          ((buildLocalReverseQuotient_adj P block hblock arcs harcs x y).mp edge)
          (@Digraph.Walk.nil P.blockQuotientDigraph x))).trans
        (congrArg (fun count : ℕ => count + 1) ih)

include hblock harcs in
theorem buildLocalReverseQuotient_isDAG : (buildLocalQuotient P block arcs true).val.IsDAG := by
  intro vertex walk
  exact (localReverseQuotientWalkToPaper_edges P block hblock arcs harcs walk).symm.trans
    (P.blockQuotient_isDAG vertex (localReverseQuotientWalkToPaper P block hblock arcs harcs walk))

include hblock harcs in
theorem buildLocalReverseQuotient_reachable (B C : Fin P.numBlocks) :
    (buildLocalQuotient P block arcs true).val.Reachable B C ↔
      P.blockQuotientDigraph.Reachable C B := by
  constructor
  · rintro ⟨walk⟩
    exact ⟨localReverseQuotientWalkToPaper P block hblock arcs harcs walk⟩
  · rintro ⟨walk⟩
    exact ⟨paperWalkToLocalReverseQuotient P block hblock arcs harcs walk⟩

include hblock harcs in
theorem buildLocalReverseQuotient_macroFreeReachable (x y : StateVertex P) :
    (buildLocalQuotient P block arcs true).val.Reachable (block x) (block y) ↔
      MacroFreeReachable P y x := by
  rw [hblock,hblock,buildLocalReverseQuotient_reachable P block hblock arcs harcs]
  exact radialQuotient_reachable_iff P y x

end SSSP.Local
