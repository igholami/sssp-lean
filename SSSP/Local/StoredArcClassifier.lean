import SSSP.Local.ArcComparisonProgram
import SSSP.Local.StatePackingConstruction

/-! Constant-size classification from explicit retained scalar/flag arrays.
Shell and scaled-coordinate preparation are separate prerequisites. -/
set_option autoImplicit false
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure StoredRadialTables where
  coordinate : Fin G.n → ℝ
  coordinate_eq : ∀v, coordinate v=P.coord v
  native : Fin G.n → ℕ
  native_eq : ∀v,native v=P.nativeShell v
  scaled : Fin G.n → ℝ
  scaled_eq : ∀v,scaled v=(P.K:ℝ)^2*P.coord v
  pivot : Fin G.n → Bool
  pivot_eq : ∀v,pivot v=true ↔ v∈P.pivots
  macroFlag : Fin G.m → Bool
  nearFlag : Fin G.m → Bool
  farFlag : Fin G.m → Bool
  radialFlag : Fin G.m → Bool
  macro_eq : ∀e,macroFlag e=P.isMacro e
  near_eq : ∀e,nearFlag e=P.isNearRadial e
  far_eq : ∀e,farFlag e=P.isFarPosRadial e
  radial_eq : ∀e,radialFlag e=P.isPivotRadial e

structure ArcStateFields (n : ℕ) where
  physical : Fin n
  kind : CopyKind
  native : ℕ
  shell : ℕ
  coordinate : ℝ
  scaled : ℝ
  pivot : Bool

structure ArcEdgeFields (n : ℕ) where
  u : Fin n
  v : Fin n
  macroFlag : Bool
  nearFlag : Bool
  farFlag : Bool
  radialFlag : Bool

noncomputable def readArcStateFields (tables : StoredRadialTables P) (z : StateVertex P) : Comp (ArcStateFields G.n) :=
  Comp.bind (Comp.emit .arrayRead z.val.1) fun physical =>
  Comp.bind (Comp.emit .arrayRead z.val.2) fun kind =>
  Comp.bind (Comp.emit .arrayRead (tables.native physical)) fun native =>
  Comp.bind (match kind with
    | .inLower => Comp.emit .wordSub (native-1)
    | .outUpper => Comp.emit .wordAdd (native+1)
    | _ => Comp.pure native) fun shell =>
  Comp.bind (Comp.emit .arrayRead (tables.coordinate physical)) fun coordinate =>
  Comp.bind (Comp.emit .arrayRead (tables.scaled physical)) fun scaled =>
  Comp.bind (Comp.emit .arrayRead (tables.pivot physical)) fun pivot =>
    Comp.pure ⟨physical,kind,native,shell,coordinate,scaled,pivot⟩

noncomputable def readArcEdgeFields (tables : StoredRadialTables P) (e : Fin G.m) : Comp (ArcEdgeFields G.n) :=
  Comp.bind (Comp.emit .arrayRead (G.u e)) fun u =>
  Comp.bind (Comp.emit .arrayRead (G.v e)) fun v =>
  Comp.bind (Comp.emit .arrayRead (tables.macroFlag e)) fun macroFlag =>
  Comp.bind (Comp.emit .arrayRead (tables.nearFlag e)) fun nearFlag =>
  Comp.bind (Comp.emit .arrayRead (tables.farFlag e)) fun farFlag =>
  Comp.bind (Comp.emit .arrayRead (tables.radialFlag e)) fun radialFlag =>
    Comp.pure ⟨u,v,macroFlag,nearFlag,farFlag,radialFlag⟩

namespace ArcComparison
 def all3 (a b c : ArcComparison) := conjunction a (conjunction b c)
 def kindIs (state : ArcStateFields G.n) (kind : CopyKind) := wordEq (copyKindEquiv state.kind).val (copyKindEquiv kind).val
 def inward (state : ArcStateFields G.n) := literal state.kind.isInward
 def outward (state : ArcStateFields G.n) := literal state.kind.isOutward
 def edgeStep (edge : ArcEdgeFields G.n) (x y : ArcStateFields G.n) :=
  disjunction (conjunction (wordEq edge.u.val x.physical.val) (wordEq edge.v.val y.physical.val))
    (conjunction (wordEq edge.u.val y.physical.val) (wordEq edge.v.val x.physical.val))

 def stateArcExpression (x y : ArcStateFields G.n) (edge : ArcEdgeFields G.n) : ArcKind G.m → ArcComparison
  | .phaseSwitch => all3 (wordEq x.physical.val y.physical.val) (inward x) (kindIs y .outNative)
  | .intrastate _ => all3 (literal edge.nearFlag) (edgeStep edge x y)
      (disjunction (all3 (inward x) (inward y) (wordEq x.shell y.shell))
        (all3 (outward x) (outward y) (wordEq x.shell y.shell)))
  | .nearTransfer _ => all3 (literal edge.nearFlag) (edgeStep edge x y)
      (disjunction (all3 (inward x) (kindIs y .inNative) (wordLt y.native x.shell))
        (all3 (outward x) (kindIs y .outNative) (wordLt x.shell y.native)))
  | .farTransfer _ => all3 (literal edge.farFlag) (edgeStep edge x y)
      (disjunction (all3 (inward x) (kindIs y .inNative) (realLt y.scaled x.coordinate))
        (all3 (outward x) (kindIs y .outNative) (realLt x.scaled y.coordinate)))
  | .pivotRadial _ => all3 (literal edge.radialFlag) (edgeStep edge x y)
      (disjunction (conjunction (realLt 0 x.coordinate) (all3 (inward x) (literal y.pivot) (kindIs y .inNative)))
        (conjunction (literal x.pivot) (all3 (kindIs x .outNative) (realLt 0 y.coordinate) (kindIs y .outNative))))
  | .macroReset _ => all3 (literal edge.macroFlag) (edgeStep edge x y) (kindIs y .inNative)
end ArcComparison

noncomputable def classifyStoredArc (tables : StoredRadialTables P) (x y : StateVertex P) (kind : ArcKind G.m) : Comp Bool :=
  Comp.bind (readArcStateFields P tables x) fun source =>
  Comp.bind (readArcStateFields P tables y) fun target =>
  Comp.bind (Comp.emit .branch kind) fun kind =>
    match kind with
    | .phaseSwitch => (ArcComparison.stateArcExpression source target
        ⟨source.physical,target.physical,false,false,false,false⟩ .phaseSwitch).evaluate
    | .intrastate e | .nearTransfer e | .farTransfer e | .pivotRadial e | .macroReset e =>
        Comp.bind (readArcEdgeFields P tables e) fun edge =>
          (ArcComparison.stateArcExpression source target edge kind).evaluate

 theorem classifyStoredArc_correct (tables : StoredRadialTables P) (x y : StateVertex P) (kind : ArcKind G.m) :
    (classifyStoredArc P tables x y kind).val=true ↔ P.HasArc x y kind := by
  cases kind <;>
    simp only [classifyStoredArc,Comp.bind_val',Comp.emit_val,readArcStateFields,readArcEdgeFields,Comp.pure_val,
      ArcComparison.evaluate_correct,ArcComparison.stateArcExpression,ArcComparison.all3,ArcComparison.edgeStep,
      ArcComparison.inward,ArcComparison.outward,ArcComparison.kindIs,ArcComparison.truth,HasArc]
  all_goals
    simp only [tables.coordinate_eq,tables.native_eq,tables.scaled_eq,tables.macro_eq,tables.near_eq,
      tables.far_eq,tables.radial_eq,tables.pivot_eq,statePhys,stateKind,stateIsInward,stateIsOutward,stateShell,
      Multigraph.EdgeStep,Fin.val_inj]
    cases hx : x.val.2 <;> cases hy : y.val.2 <;>
      simp only [hx,hy,copyKindEquiv,Equiv.coe_fn_mk,CopyKind.isInward,CopyKind.isOutward]
  all_goals try simp only [Fin.val_ofNat, Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceLT,
    and_true,true_and,and_false,false_and,or_false,false_or,or_true,true_or,eq_self_iff_true,
    Bool.true_eq_false,Bool.false_eq_true]
  all_goals try simp only [Comp.emit_val,Comp.pure_val,Nat.add_right_cancel_iff]
  all_goals first | rfl | tauto

 theorem readArcStateFields_cost (tables : StoredRadialTables P) (z : StateVertex P) :
    (readArcStateFields P tables z).cost ≤ 7 := by
  simp only [readArcStateFields,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases z.val.2 <;> simp [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

@[simp] theorem readArcEdgeFields_cost (tables : StoredRadialTables P) (e : Fin G.m) :
    (readArcEdgeFields P tables e).cost=6 := rfl

 theorem stateArcExpression_cost (x y : ArcStateFields G.n) (edge : ArcEdgeFields G.n) (kind : ArcKind G.m) :
    (ArcComparison.stateArcExpression x y edge kind).evaluate.cost ≤ 40 := by
  rw [ArcComparison.evaluate_cost]
  cases kind <;>
    simp [ArcComparison.stateArcExpression,ArcComparison.comparisons,ArcComparison.all3,
      ArcComparison.kindIs,ArcComparison.inward,ArcComparison.outward,ArcComparison.edgeStep]

 theorem classifyStoredArc_cost (tables : StoredRadialTables P) (x y : StateVertex P) (kind : ArcKind G.m) :
    (classifyStoredArc P tables x y kind).cost ≤ 61 := by
  have hx := readArcStateFields_cost P tables x
  have hy := readArcStateFields_cost P tables y
  simp only [classifyStoredArc,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases kind <;> simp only [Comp.bind_cost',readArcEdgeFields_cost]
  all_goals simp only [ArcComparison.evaluate_cost,ArcComparison.stateArcExpression,ArcComparison.comparisons,
    ArcComparison.all3,ArcComparison.kindIs,ArcComparison.inward,ArcComparison.outward,ArcComparison.edgeStep]
  all_goals omega

end SSSP.Local
