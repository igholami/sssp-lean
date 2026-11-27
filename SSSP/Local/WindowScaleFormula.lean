import SSSP.Local.NativeShellPropagation
import SSSP.Local.StoredArcClassifier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

noncomputable def shellWindowExponent (state : StateVertex P) : ℕ :=
  if P.stateKind state=CopyKind.inNative ∨P.stateKind state=CopyKind.outUpper then
    P.nativeShell (P.statePhys state) else P.nativeShell (P.statePhys state)-1

noncomputable def shellWindowScale (state : StateVertex P) : ℝ :=
  if P.stateIsInward state=true then P.stateBottom state
  else if P.stateShell state=0 then P.stateBottom state
  else P.compAnchor (P.statePhys state)*(P.K : ℝ)^(P.stateShell state-1)

theorem shellWindowScale_exponent (state : StateVertex P) :
    shellWindowScale P state=P.compAnchor (P.statePhys state)*(P.K : ℝ)^(shellWindowExponent P state) := by
  rcases state with ⟨⟨v,kind⟩,valid⟩
  cases kind <;> by_cases hn : P.nativeShell v=0 <;>
    simp [shellWindowScale,shellWindowExponent,stateIsInward,stateKind,statePhys,
      CopyKind.isInward,stateShell,stateBottom,hn]

noncomputable def readGenericStoredBlockScale {b : ℕ} (representative : Fin b →StateVertex P)
    (tables : StoredRadialTables P) (shells : StoredNativeShellForest P)
    (hcap : ∀v,P.nativeShell v<(shells.grids (shells.component v)).size) (B : Fin b) :
    Comp {scale : ℝ //scale=shellWindowScale P (representative B)} := by
  let state:=representative B
  let physical:=Comp.emit .arrayRead (P.statePhys state)
  let kind:=Comp.emit .arrayRead (P.stateKind state)
  let native:=Comp.emit .arrayRead (tables.native physical.val)
  let below:=Comp.emit .wordSub (native.val-1)
  let choose:=Comp.emit .wordCmp (decide (kind.val=CopyKind.inNative ∨kind.val=CopyKind.outUpper))
  let branch:=Comp.emit .branch choose.val
  let exponent:=if branch.val then Comp.emit .wordAdd (native.val+0) else Comp.emit .wordAdd (below.val+0)
  let component:=Comp.emit .arrayRead (shells.component physical.val)
  let grid:=Comp.emit .arrayRead (shells.grids component.val)
  have he : exponent.val=shellWindowExponent P state :=by
    by_cases hk : P.stateKind state=CopyKind.inNative ∨P.stateKind state=CopyKind.outUpper
    all_goals simp [exponent,branch,choose,below,native,kind,physical,hk,shellWindowExponent,tables.native_eq]
  have hle : exponent.val≤P.nativeShell physical.val :=by
    rw [he]
    change shellWindowExponent P state≤P.nativeShell (P.statePhys state)
    unfold shellWindowExponent
    split_ifs <;> omega
  have hb : exponent.val<grid.val.size :=lt_of_le_of_lt hle (hcap physical.val)
  let scale:=Comp.emit .arrayRead (grid.val[exponent.val]'hb)
  have hv : scale.val=shellWindowScale P state :=by
    change (shells.grids (shells.component physical.val))[exponent.val]'hb=_
    rw [shells.grid_eq _ _ hb,he]
    exact (shellWindowScale_exponent P state).symm
  exact {
    val:=⟨scale.val,hv⟩
    trace:=physical.trace++kind.trace++native.trace++below.trace++choose.trace++branch.trace++
      exponent.trace++component.trace++grid.trace++scale.trace }

theorem readGenericStoredBlockScale_cost {b : ℕ} (representative : Fin b →StateVertex P)
    (tables : StoredRadialTables P) (shells : StoredNativeShellForest P)
    (hcap : ∀v,P.nativeShell v<(shells.grids (shells.component v)).size) (B : Fin b) :
    (readGenericStoredBlockScale P representative tables shells hcap B).cost=10 := by
  unfold readGenericStoredBlockScale
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split_ifs <;> rfl

end SSSP.Local
