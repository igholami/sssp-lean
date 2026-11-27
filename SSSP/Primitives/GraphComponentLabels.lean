import SSSP.Primitives.ComponentLabels
import SSSP.Primitives.MST

/-! Component metadata obtained by scanning retained physical edge identifiers. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Read the endpoints of exactly the supplied retained edges. -/
def readComponentEndpoints (G : Multigraph) :
    List (Fin G.m) → Comp (List (Fin G.n × Fin G.n))
  | [] => Comp.pure []
  | e :: rest =>
      Comp.bind (Comp.emit .arrayRead (G.u e)) fun u =>
      Comp.bind (Comp.emit .arrayRead (G.v e)) fun v =>
      Comp.bind (readComponentEndpoints G rest) fun tail =>
        Comp.emit .arrayWrite ((u,v) :: tail)

@[simp] theorem readComponentEndpoints_val (G : Multigraph) (edges : List (Fin G.m)) :
    (readComponentEndpoints G edges).val = edges.map (fun e => (G.u e,G.v e)) := by
  induction edges with
  | nil => rfl
  | cons e rest ih => simp only [readComponentEndpoints,Comp.bind_val',Comp.emit_val,ih,List.map_cons]

@[simp] theorem readComponentEndpoints_cost (G : Multigraph) (edges : List (Fin G.m)) :
    (readComponentEndpoints G edges).cost = 3 * edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [readComponentEndpoints,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

theorem componentUnionEquiv_iff (G : Multigraph) (edges : List (Fin G.m)) (u v : Fin G.n) :
    ufEquiv (edges.map (fun e => UFOp.union (G.u e) (G.v e))) u v ↔
      ReachableIn G edges.toFinset u v := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨e,he,heq⟩ := List.mem_map.mp hab
      have heq' : G.u e = a ∧ G.v e = b := by
        simpa only [UFOp.union.injEq] using heq
      exact reachableIn_of_edge (List.mem_toFinset.mpr he) (Or.inl heq')
    | refl a => exact reachableIn_refl _ a
    | symm a b hab ih => exact reachableIn_symm ih
    | trans a b c hab hbc ih1 ih2 => exact reachableIn_trans ih1 ih2
  · rintro ⟨p,hp⟩
    have hwalk : ∀ {a b : Fin G.n} (q : G.Walk a b), WalkUsesOnly edges.toFinset q →
        ufEquiv (edges.map (fun e => UFOp.union (G.u e) (G.v e))) a b := by
      intro a b q
      induction q with
      | nil a => intro _; exact Relation.EqvGen.refl a
      | @cons a b c e hs rest ih =>
        intro hq
        have he := List.mem_toFinset.mp hq.1
        have hrel : ufEquiv (edges.map (fun e => UFOp.union (G.u e) (G.v e))) a b := by
          rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
          · exact Relation.EqvGen.rel a b (List.mem_map.mpr ⟨e,he,by rw [hu,hv]⟩)
          · exact Relation.EqvGen.symm b a (Relation.EqvGen.rel b a
              (List.mem_map.mpr ⟨e,he,by rw [hu,hv]⟩))
        exact Relation.EqvGen.trans a b c hrel (ih hq.2)
    exact hwalk p hp

structure GraphComponentData (G : Multigraph) (edges : List (Fin G.m)) where
  representative : Fin G.n → Fin G.n
  related : ∀ v, ReachableIn G edges.toFinset v (representative v)
  least : ∀ v w, ReachableIn G edges.toFinset v w → representative v ≤ w
  same_iff : ∀ v w, representative v = representative w ↔ ReachableIn G edges.toFinset v w
  representatives : List (Fin G.n)
  representatives_nodup : representatives.Nodup
  representatives_mem : ∀ v, v ∈ representatives ↔ representative v = v
  representative_mem : ∀ v, representative v ∈ representatives

/-- All component data are derived from the returned endpoint and representative
arrays. The connectivity relation is used only in the certificates. -/
def buildGraphComponentData (G : Multigraph) (edges : List (Fin G.m)) :
    Comp (GraphComponentData G edges) :=
  let pairRun := readComponentEndpoints G edges
  let pairs : {xs : List (Fin G.n × Fin G.n) // xs = edges.map (fun e => (G.u e,G.v e))} :=
    ⟨pairRun.val,readComponentEndpoints_val G edges⟩
  Comp.bind (⟨pairs,pairRun.trace⟩ : Comp {xs : List (Fin G.n × Fin G.n) // xs = edges.map (fun e => (G.u e,G.v e))}) fun pairs =>
    Comp.bind (buildComponentLabels pairs.val) fun labels =>
      let repRun := collectComponentRepresentatives labels.representative (List.finRange G.n)
      have hrel : ∀ u v, ufEquiv (pairs.val.map (fun p => UFOp.union p.1 p.2)) u v ↔
          ReachableIn G edges.toFinset u v := by
        intro u v
        rw [pairs.property,List.map_map]
        exact componentUnionEquiv_iff G edges u v
      have hrep : ∀ v, v ∈ repRun.val ↔ labels.representative v = v := by
        intro v
        rw [collectComponentRepresentatives_val]
        simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
      {val := {
        representative := labels.representative
        related := fun v => (hrel v _).mp (labels.related v)
        least := fun v w h => labels.least v w ((hrel v w).mpr h)
        same_iff := fun v w => (labels.same_iff v w).trans (hrel v w)
        representatives := repRun.val
        representatives_nodup := by
          rw [collectComponentRepresentatives_val]
          exact (List.nodup_finRange G.n).filter _
        representatives_mem := hrep
        representative_mem := fun v => (hrep _).mpr (labels.idempotent v)
      },trace := repRun.trace}

theorem buildGraphComponentData_cost (G : Multigraph) (hn : 1 ≤ G.n) (edges : List (Fin G.m)) :
    ((buildGraphComponentData G edges).cost : ℝ) ≤
      120 * ((edges.length : ℝ) + (G.n : ℝ) * tau G.n) := by
  let pairs := (readComponentEndpoints G edges).val
  let labels := (buildComponentLabels pairs).val
  have hp := readComponentEndpoints_cost G edges
  have hc := buildComponentLabels_cost hn pairs
  have hr := collectComponentRepresentatives_cost labels.representative (List.finRange G.n)
  have hlen : pairs.length = edges.length := by simp [pairs]
  rw [hlen] at hc
  simp only [List.length_finRange] at hr
  have ht : (buildGraphComponentData G edges).cost = (readComponentEndpoints G edges).cost +
      ((buildComponentLabels pairs).cost +
        (collectComponentRepresentatives labels.representative (List.finRange G.n)).cost) := by
    unfold buildGraphComponentData
    rw [Comp.bind_cost',Comp.bind_cost']
    rfl
  rw [ht,Nat.cast_add,Nat.cast_add]
  have hpR : ((readComponentEndpoints G edges).cost : ℝ) = 3 * (edges.length : ℝ) := by exact_mod_cast hp
  have hrR : ((collectComponentRepresentatives labels.representative (List.finRange G.n)).cost : ℝ) ≤
      3 * (G.n : ℝ) := by exact_mod_cast hr
  have hn0 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ edges.length := Nat.cast_nonneg _
  have hτ := tau_ge_two G.n
  nlinarith

end SSSP.Primitives
