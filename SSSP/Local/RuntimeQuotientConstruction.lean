import SSSP.Local.RuntimeBlockConstruction
import SSSP.Local.LocalQuotientConstruction

/-! Quotient DAGs on actual packed component identifiers, transported to the
paper quotient only inside the correctness proof. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)
  (partition : RuntimeBlockPartition P index) (arcs : List (StoredArcRecord P))
  (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)

noncomputable def buildRuntimeQuotient : Comp Digraph :=
  buildLocalQuotient P (fun z=>partition.stateBlock (index z)) arcs false

 theorem buildRuntimeQuotient_cost : (buildRuntimeQuotient P index partition arcs).cost ≤
    partition.size+9*arcs.length := buildLocalQuotient_cost P _ arcs false

include ha

 theorem runtimeQuotient_adj (B C : Fin partition.size) :
    C∈(buildRuntimeQuotient P index partition arcs).val.adj B ↔
      partition.canonicalEquiv C∈P.blockQuotientDigraph.adj (partition.canonicalEquiv B) := by
  change C∈(buildDirectedAdjacency (fun r : StoredArcRecord P => partition.stateBlock (index r.1))
    (fun r => partition.stateBlock (index r.2.1))
      (filterLocalQuotientArcs P (fun z=>partition.stateBlock (index z)) arcs).val).val B ↔ _
  rw [buildDirectedAdjacency_mem,filterLocalQuotientArcs_val,P.mem_blockQuotient_adj_iff]
  constructor
  · rintro ⟨⟨x,y,kind⟩,hm,hx,hy⟩
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hm
    have hf := of_decide_eq_true hf
    refine ⟨fun he=>hf.2 (hx.trans ((partition.canonicalEquiv.injective he).trans hy.symm)),x,y,kind,?_,?_,
      (ha x y kind).mp hm,hf.1⟩
    · rw [← partition.canonicalEquiv_block x,hx]
    · rw [← partition.canonicalEquiv_block y,hy]
  · rintro ⟨hne,x,y,kind,hx,hy,hm,hmacro⟩
    have hx' : partition.stateBlock (index x)=B := partition.canonicalEquiv.injective (by
      rw [partition.canonicalEquiv_block,hx])
    have hy' : partition.stateBlock (index y)=C := partition.canonicalEquiv.injective (by
      rw [partition.canonicalEquiv_block,hy])
    refine ⟨(x,y,kind),List.mem_filter.mpr ⟨(ha x y kind).mpr hm,?_⟩,hx',hy'⟩
    apply decide_eq_true
    refine ⟨hmacro,?_⟩
    intro he
    apply hne
    exact congrArg partition.canonicalEquiv (hx'.symm.trans (he.trans hy'))

noncomputable def runtimeQuotientWalkToPaper :
    ∀ {B C : Fin partition.size}, (buildRuntimeQuotient P index partition arcs).val.Walk B C →
      P.blockQuotientDigraph.Walk (partition.canonicalEquiv B) (partition.canonicalEquiv C)
  | _,_,.nil _ => .nil _
  | _,_,.cons edge rest => .cons ((runtimeQuotient_adj P index partition arcs ha _ _).mp edge)
      (runtimeQuotientWalkToPaper rest)

noncomputable def paperWalkToRuntimeQuotient :
    ∀ {B C : Fin P.numBlocks}, P.blockQuotientDigraph.Walk B C →
      (buildRuntimeQuotient P index partition arcs).val.Walk
        (partition.canonicalEquiv.symm B) (partition.canonicalEquiv.symm C)
  | _,_,.nil _ => .nil _
  | _,_,.cons edge rest => .cons ((runtimeQuotient_adj P index partition arcs ha _ _).mpr (by
      exact Eq.mpr (congrArg₂ (fun u v => v∈P.blockQuotientDigraph.adj u)
        (partition.canonicalEquiv.apply_symm_apply _) (partition.canonicalEquiv.apply_symm_apply _)) edge)) (paperWalkToRuntimeQuotient rest)

 theorem runtimeQuotientWalkToPaper_edges {B C : Fin partition.size}
    (walk : (buildRuntimeQuotient P index partition arcs).val.Walk B C) :
    (runtimeQuotientWalkToPaper P index partition arcs ha walk).edges=walk.edges := by
  induction walk using @Digraph.Walk.rec (buildRuntimeQuotient P index partition arcs).val with
  | nil => rfl
  | cons edge rest ih => simp only [runtimeQuotientWalkToPaper,Digraph.Walk.edges,ih]

 theorem runtimeQuotient_isDAG : (buildRuntimeQuotient P index partition arcs).val.IsDAG := by
  intro v walk
  exact (runtimeQuotientWalkToPaper_edges P index partition arcs ha walk).symm.trans
    (P.blockQuotient_isDAG _ (runtimeQuotientWalkToPaper P index partition arcs ha walk))

 theorem runtimeQuotient_reachable (B C : Fin partition.size) :
    (buildRuntimeQuotient P index partition arcs).val.Reachable B C ↔
      P.blockQuotientDigraph.Reachable (partition.canonicalEquiv B) (partition.canonicalEquiv C) := by
  constructor
  · rintro ⟨walk⟩
    exact ⟨runtimeQuotientWalkToPaper P index partition arcs ha walk⟩
  · rintro ⟨walk⟩
    have hh := paperWalkToRuntimeQuotient P index partition arcs ha walk
    apply Nonempty.intro
    simpa only [partition.canonicalEquiv.symm_apply_apply] using hh

 theorem runtimeQuotient_macroFreeReachable (x y : StateVertex P) :
    (buildRuntimeQuotient P index partition arcs).val.Reachable
      (partition.stateBlock (index x)) (partition.stateBlock (index y)) ↔ MacroFreeReachable P x y := by
  rw [runtimeQuotient_reachable P index partition arcs ha,partition.canonicalEquiv_block,
    partition.canonicalEquiv_block]
  exact radialQuotient_reachable_iff P x y

end SSSP.Local
