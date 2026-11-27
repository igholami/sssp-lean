import SSSP.Local.RuntimeQuotientConstruction

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {n : ℕ} (index : StateVertex P ≃ Fin n)
  (partition : RuntimeBlockPartition P index) (arcs : List (StoredArcRecord P))
  (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind)

noncomputable def buildRuntimeReverseQuotient : Comp Digraph :=
  buildLocalQuotient P (fun z=>partition.stateBlock (index z)) arcs true

 theorem buildRuntimeReverseQuotient_cost : (buildRuntimeReverseQuotient P index partition arcs).cost ≤
    partition.size+9*arcs.length := buildLocalQuotient_cost P _ arcs true

 theorem runtimeReverseQuotient_adj (B C : Fin partition.size) :
    C∈(buildRuntimeReverseQuotient P index partition arcs).val.adj B ↔
      B∈(buildRuntimeQuotient P index partition arcs).val.adj C := by
  change C∈(buildDirectedAdjacency (fun r : StoredArcRecord P => partition.stateBlock (index r.2.1))
    (fun r => partition.stateBlock (index r.1))
      (filterLocalQuotientArcs P (fun z=>partition.stateBlock (index z)) arcs).val).val B ↔
    B∈(buildDirectedAdjacency (fun r : StoredArcRecord P => partition.stateBlock (index r.1))
    (fun r => partition.stateBlock (index r.2.1))
      (filterLocalQuotientArcs P (fun z=>partition.stateBlock (index z)) arcs).val).val C
  simp only [buildDirectedAdjacency_mem]
  constructor <;> rintro ⟨r,hm,h1,h2⟩ <;> exact ⟨r,hm,h2,h1⟩

noncomputable def runtimeReverseWalkToForward :
    ∀ {B C : Fin partition.size}, (buildRuntimeReverseQuotient P index partition arcs).val.Walk B C →
      (buildRuntimeQuotient P index partition arcs).val.Walk C B
  | _,_,.nil _ => .nil _
  | _,_,@Digraph.Walk.cons _ x y z edge rest =>
      (runtimeReverseWalkToForward rest).append
        (.cons ((runtimeReverseQuotient_adj P index partition arcs x y).mp edge)
          (@Digraph.Walk.nil (buildRuntimeQuotient P index partition arcs).val x))

noncomputable def runtimeForwardWalkToReverse :
    ∀ {B C : Fin partition.size}, (buildRuntimeQuotient P index partition arcs).val.Walk B C →
      (buildRuntimeReverseQuotient P index partition arcs).val.Walk C B
  | _,_,.nil _ => .nil _
  | _,_,@Digraph.Walk.cons _ x y z edge rest =>
      (runtimeForwardWalkToReverse rest).append
        (.cons ((runtimeReverseQuotient_adj P index partition arcs y x).mpr edge)
          (@Digraph.Walk.nil (buildRuntimeReverseQuotient P index partition arcs).val x))

private theorem edges_append {Q : Digraph} {x y z : Fin Q.k} (p : Q.Walk x y) (q : Q.Walk y z) :
    (p.append q).edges=p.edges+q.edges := by
  induction p with
  | nil => simp [Digraph.Walk.append,Digraph.Walk.edges]
  | cons edge rest ih => simp [Digraph.Walk.append,Digraph.Walk.edges,ih,Nat.add_assoc,Nat.add_comm]

 theorem runtimeReverseWalkToForward_edges {B C : Fin partition.size}
    (walk : (buildRuntimeReverseQuotient P index partition arcs).val.Walk B C) :
    (runtimeReverseWalkToForward P index partition arcs walk).edges=walk.edges := by
  induction walk using @Digraph.Walk.rec (buildRuntimeReverseQuotient P index partition arcs).val with
  | nil => rfl
  | @cons x y z edge rest ih =>
    exact (edges_append (runtimeReverseWalkToForward P index partition arcs rest)
      (@Digraph.Walk.cons (buildRuntimeQuotient P index partition arcs).val y x x
        ((runtimeReverseQuotient_adj P index partition arcs x y).mp edge)
        (@Digraph.Walk.nil (buildRuntimeQuotient P index partition arcs).val x))).trans
      (congrArg (fun count : ℕ => count+1) ih)

include ha in
 theorem runtimeReverseQuotient_isDAG : (buildRuntimeReverseQuotient P index partition arcs).val.IsDAG := by
  intro v walk
  exact (runtimeReverseWalkToForward_edges P index partition arcs walk).symm.trans
    (runtimeQuotient_isDAG P index partition arcs ha _ (runtimeReverseWalkToForward P index partition arcs walk))

 theorem runtimeReverseQuotient_reachable (B C : Fin partition.size) :
    (buildRuntimeReverseQuotient P index partition arcs).val.Reachable B C ↔
      (buildRuntimeQuotient P index partition arcs).val.Reachable C B := by
  constructor
  · rintro ⟨walk⟩; exact ⟨runtimeReverseWalkToForward P index partition arcs walk⟩
  · rintro ⟨walk⟩; exact ⟨runtimeForwardWalkToReverse P index partition arcs walk⟩

include ha in
 theorem runtimeReverseQuotient_macroFreeReachable (x y : StateVertex P) :
    (buildRuntimeReverseQuotient P index partition arcs).val.Reachable
      (partition.stateBlock (index x)) (partition.stateBlock (index y)) ↔ MacroFreeReachable P y x := by
  rw [runtimeReverseQuotient_reachable]
  exact runtimeQuotient_macroFreeReachable P index partition arcs ha y x

end SSSP.Local
