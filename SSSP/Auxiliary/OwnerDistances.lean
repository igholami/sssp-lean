import SSSP.Auxiliary.AtomLocalSetup
import SSSP.Auxiliary.FamilySchedule
import SSSP.Evaluation.ClippedSemantics

/-!
# Retained auxiliary atom representations for OwnerDistances

This module constructs and retains the family schedule and local hierarchy
bundles consumed by the activation-driven interpreter in `OwnerSchedulerCore`.
-/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

/-- An actual retained local bundle, tagged by its nonroot auxiliary atom. -/
def OwnerAtomEntry (hmst : T.IsMST) :=
  (p : {r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert}) ×
    AtomLocalBundle D cert hmst p.1 p.2

/-- Construct and retain each atom representation in the supplied order. -/
noncomputable def buildOwnerAtomBundlesList (hmst : T.IsMST) :
    List {r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert} →
    Comp (List (OwnerAtomEntry D cert hmst))
  | [] => Comp.pure []
  | p :: rest =>
    Comp.bind (buildAtomLocal D cert hmst p.1 p.2) fun localBundle =>
    Comp.bind (buildOwnerAtomBundlesList hmst rest) fun bundles =>
      Comp.pure (⟨p, localBundle⟩ :: bundles)

theorem buildOwnerAtomBundlesList_atoms (hmst : T.IsMST)
    (l : List {r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert}) :
    ((buildOwnerAtomBundlesList D cert hmst l).val.map Sigma.fst) = l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [buildOwnerAtomBundlesList, Comp.bind_val', Comp.pure_val, List.map_cons]
    exact congrArg (p :: ·) ih

theorem buildOwnerAtomBundlesList_cost (hmst : T.IsMST)
    (l : List {r : Fin (auxGraph D cert).n // r ≠ auxRoot D cert}) :
    (buildOwnerAtomBundlesList D cert hmst l).cost =
      (buildAtomLocalsList D cert hmst l).cost := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [buildOwnerAtomBundlesList, buildAtomLocalsList, Comp.bind_cost',
      Comp.pure_cost, add_zero, ih]

/-- The scheduler's preprocessing output retains the schedule and all local
state hierarchies, instead of discarding computed atom bundles. -/
structure OwnerDistanceSetup (hmst : T.IsMST) where
  schedule : FamilyScheduleData G T hmst b D cert
  atoms : List (OwnerAtomEntry D cert hmst)
  atoms_eq : atoms.map Sigma.fst = atomRepList D cert hmst

noncomputable def buildOwnerDistanceSetup (hmst : T.IsMST) :
    Comp (OwnerDistanceSetup D cert hmst) :=
  Comp.bind (buildFamilySchedule D cert hmst) fun schedule =>
  Comp.bindWith (buildOwnerAtomBundlesList D cert hmst (atomRepList D cert hmst)) fun atoms hatoms =>
    Comp.pure
      { schedule := schedule
        atoms := atoms
        atoms_eq := by
          rw [hatoms]
          exact buildOwnerAtomBundlesList_atoms D cert hmst (atomRepList D cert hmst)}

theorem buildOwnerDistanceSetup_cost (hmst : T.IsMST) :
    ((buildOwnerDistanceSetup D cert hmst).cost : ℝ) ≤
      C_fam * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) +
      C_atom_setup * ((G.m : ℝ) + (G.n : ℝ) *
        (1 + Real.logb 2 (Real.logb 2 ((b : ℝ) + 4)))) := by
  unfold buildOwnerDistanceSetup
  simp only [Comp.bind_cost', Comp.bindWith_cost, Comp.pure_cost, add_zero, buildOwnerAtomBundlesList_cost,
    Nat.cast_add]
  exact add_le_add (buildFamilySchedule_cost_le D cert hmst)
    (buildAllAtomLocals_cost_le D cert hmst)

end SSSP.Auxiliary
