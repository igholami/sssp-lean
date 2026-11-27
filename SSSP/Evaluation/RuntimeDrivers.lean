import SSSP.Evaluation.RuntimeVisitNode

/-! Paper evaluator drivers using the successive-step runtime traversal. -/
set_option autoImplicit false
namespace SSSP.Evaluation
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def processRootsRuntime {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) : List (Fin ONH.K) → EvalState ONH hN → Comp (EvalState ONH hN)
  | [], st => Comp.pure st
  | r :: rest, st =>
    let p0 := ONH.leafLo r
    if hp : p0 < D.N then
      Comp.bind (splitFindminSFM.findMin st.sfm ⟨p0, hp⟩) fun ke =>
        match ke.key with
        | none => processRootsRuntime aux rest st
        | some D0 =>
          Comp.bind (Comp.realAdd D0 (ONH.S r)) fun exp =>
          Comp.bind (Comp.realAdd exp 1) fun hi =>
          Comp.bind (visitNodeRuntime aux ONH.K r D0 hi (exp : WithTop ℝ) none st) fun st' =>
            processRootsRuntime aux rest st'
    else processRootsRuntime aux rest st

/-- **Algorithm 2 on an `OrderedNormalizedHierarchy D`** (Section 4.3):
Evaluates all roots in condensation order from initial offer map `initOffer`. -/
noncomputable def evaluateOrderedNormalizedRuntime {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (initOffer : Fin D.N → WithTop ℝ) : Comp (EvalOutput D) :=
  if hN0 : D.N = 0 then
    Comp.pure { emitted := fun _ => ⊤, tent := initOffer }
  else
    have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    Comp.bind (buildEvalAux ONH) fun aux =>
    Comp.bind (initEvalState ONH hN initOffer) fun st0 =>
    Comp.bind (processRootsRuntime aux ONH.rootOrder st0) fun stF =>
      Comp.pure { emitted := stF.emitted, tent := stF.tent }

/-- **Full End-to-End Hierarchy Evaluation (Section 4, Lemmas 4.3–4.7)**:
Reduces the `Q` initial offers, normalizes the hierarchy (`normalizeHierarchy`),
orders children & gap certificates (`orderChildren`), and runs Algorithm 2
(`evaluateOrderedNormalizedRuntime`). -/
noncomputable def evaluateHierarchyRuntime {phys : Multigraph} {D : StateGraph phys}
    (H : SeededOrderedHierarchy D) (hex : H.toOrderedHierarchy.IsExactAnc)
    (initList : List (Fin D.N × ℝ)) : Comp (EvalOutput D) :=
  Comp.bind (reduceInitOffers D initList) fun initOffer =>
  Comp.bind (normalizeHierarchy H.toOrderedHierarchy hex) fun NH =>
  Comp.bind (orderChildren NH) fun ONH =>
    evaluateOrderedNormalizedRuntime ONH initOffer

/-- Visit a single-root hierarchy across consecutive external cells `[j * q, (j + 1) * q)`
for `j = 0, 1, ..., J - 1` (Lemma 7.7 / `lem:clip`). -/
noncomputable def clippedCellLoopRuntime {phys : Multigraph} {D : StateGraph phys}
    {ONH : OrderedNormalizedHierarchy D} {hN : 1 ≤ D.N}
    (aux : EvalAux ONH) (r : Fin ONH.K) (hr : ONH.forest.parent r=none) (q : ℝ) (J : ℕ)
    (extOffers : Fin J → List (Fin D.N × ℝ)) :
    (j : ℕ) → ℝ → EvalState ONH hN → Comp (EvalState ONH hN)
  | j, curLo, st =>
    if hj : j < J then
      Comp.bind (postExtOffers (extOffers ⟨j, hj⟩) st) fun st1 =>
      Comp.bind (Comp.realAdd curLo q) fun nextLo =>
      Comp.bind (visitNodeRuntime aux ONH.K r curLo nextLo ⊤ none st1) fun st2 =>
        clippedCellLoopRuntime aux r hr q J extOffers (j + 1) nextLo st2
    else Comp.pure st
termination_by j => J - j

/-- **Lemma 7.7 (`lem:clip`) Single-Root Clipped-Cell Evaluator**:
Visits a single-root `OrderedNormalizedHierarchy D` (with all units `≤ q`) across consecutive
external cells `[j * q, (j + 1) * q)` (`j < J`), posting feasible external offers `extOffers j`
right before cell `j`, clipping local slots at cell boundaries, and resuming clipped slots at
their first live rank in the next cell. -/
noncomputable def evalClippedRootRuntime {phys : Multigraph} {D : StateGraph phys}
    (ONH : OrderedNormalizedHierarchy D) (r : Fin ONH.K) (hr : ONH.forest.parent r=none) (q : ℝ) (J : ℕ)
    (initOffer : Fin D.N → WithTop ℝ)
    (extOffers : Fin J → List (Fin D.N × ℝ)) : Comp (EvalOutput D) :=
  if hN0 : D.N = 0 then
    Comp.pure { emitted := fun _ => ⊤, tent := initOffer }
  else
    have hN : 1 ≤ D.N := Nat.pos_of_ne_zero hN0
    Comp.bind (buildEvalAux ONH) fun aux =>
    Comp.bind (initEvalState ONH hN initOffer) fun st0 =>
    Comp.bind (clippedCellLoopRuntime aux r hr q J extOffers 0 0 st0) fun stF =>
      Comp.pure { emitted := stF.emitted, tent := stF.tent }


end SSSP.Evaluation
