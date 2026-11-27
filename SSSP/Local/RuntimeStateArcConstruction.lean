import SSSP.Local.PreparedRuntimeRadialGraph
import SSSP.Primitives.DependentTable

/-! Read state identifiers from the actual dense forward array and materialize
arc endpoint and length arrays from retained arc records. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

def readDenseStateIndex (packing : DenseStatePacking P) (z : StateVertex P) :
    Comp {i : Fin packing.arrays.inverse.size // i=packing.index z} := by
  -- CopyKind is the input record's two-bit tag. The shifted vertex and
  -- added tag are the actual returned operands of the dense-table address.
  let shifted:=Comp.emit .wordShift (Nat.shiftLeft z.val.1.val 2)
  let address:=Comp.emit .wordAdd (shifted.val+(copyKindEquiv z.val.2).val)
  have address_eq : address.val=(rawStateEquiv G.n z.val).val :=by
    change Nat.shiftLeft z.val.1.val 2+(copyKindEquiv z.val.2).val=
      (copyKindEquiv z.val.2).val+4*z.val.1.val
    rw [Nat.shiftLeft_eq',Nat.shiftLeft_eq]
    norm_num
    omega

  let raw : Comp (Fin (G.n*4)) := {
    val:=⟨address.val,by rw [address_eq];exact (rawStateEquiv G.n z.val).isLt⟩
    trace:=shifted.trace++address.trace }
  have raw_eq : raw.val=rawStateEquiv G.n z.val :=Fin.ext address_eq
  let entry := Comp.emit .arrayRead (packing.arrays.index raw.val)
  have hm : raw.val∈packing.copies.ids :=by
    rw [raw_eq]
    exact ((stateRawIdentifierEquiv P packing.copies) z).property
  have present : entry.val.isSome := Option.isSome_iff_ne_none.mpr (packing.arrays.index_ne_none hm)
  let i : Fin packing.arrays.inverse.size :=
    ⟨entry.val.get present,packing.arrays.index_bound raw.val _ (Option.some_get present).symm⟩
  have hi : i=packing.index z := by
    rw [packing.index_eq]
    apply Fin.ext
    change (packing.arrays.index raw.val).get present=
      (packing.arrays.index (rawStateEquiv G.n z.val)).get _
    simp only [raw_eq]

  exact {val:=⟨i,hi⟩,trace:=raw.trace++entry.trace}

@[simp] theorem readDenseStateIndex_cost (packing : DenseStatePacking P) (z : StateVertex P) :
    (readDenseStateIndex P packing z).cost=3 := rfl

def readStoredStateArcLength : (kind : ArcKind G.m) → Comp {w : ℝ // w=P.arcLen kind}
  | .phaseSwitch => Comp.emit .realZero ⟨0,rfl⟩
  | .intrastate e => Comp.emit .arrayRead ⟨G.w e,rfl⟩
  | .nearTransfer e => Comp.emit .arrayRead ⟨G.w e,rfl⟩
  | .farTransfer e => Comp.emit .arrayRead ⟨G.w e,rfl⟩
  | .pivotRadial e => Comp.emit .arrayRead ⟨G.w e,rfl⟩
  | .macroReset e => Comp.emit .arrayRead ⟨G.w e,rfl⟩

theorem readStoredStateArcLength_cost (kind : ArcKind G.m) :
    (readStoredStateArcLength P kind).cost≤1 := by
  cases kind <;> simp only [readStoredStateArcLength,Comp.emit_cost,Comp.pure_cost] <;> omega

structure RuntimeStateArc (packing : DenseStatePacking P) (record : StoredArcRecord P) where
  src : Fin packing.arrays.inverse.size
  dst : Fin packing.arrays.inverse.size
  length : ℝ
  src_eq : src=packing.index record.1
  dst_eq : dst=packing.index record.2.1
  length_eq : length=P.arcLen record.2.2

def readRuntimeStateArc (packing : DenseStatePacking P) (records : List (StoredArcRecord P))
    (i : Fin records.length) : Comp (RuntimeStateArc P packing records[i]) :=
  let record := Comp.emitN .arrayRead 3 records[i]
  let src := readDenseStateIndex P packing record.val.1
  let dst := readDenseStateIndex P packing record.val.2.1
  let length := readStoredStateArcLength P record.val.2.2
  { val :=
      { src:=src.val.val
        dst:=dst.val.val
        length:=length.val.val
        src_eq:=src.val.property
        dst_eq:=dst.val.property
        length_eq:=length.val.property }
    trace := record.trace++src.trace++dst.trace++length.trace++List.replicate 3 .arrayWrite }

theorem readRuntimeStateArc_cost (packing : DenseStatePacking P)
    (records : List (StoredArcRecord P)) (i : Fin records.length) :
    (readRuntimeStateArc P packing records i).cost≤13 := by
  have hl := readStoredStateArcLength_cost P records[i].2.2
  unfold readRuntimeStateArc
  simp only [Comp.cost,List.length_append,List.length_replicate]
  change 3+(readDenseStateIndex P packing _).cost+(readDenseStateIndex P packing _).cost+
    (readStoredStateArcLength P _).cost+3≤13
  rw [readDenseStateIndex_cost,readDenseStateIndex_cost]
  change 3+3+3+(readStoredStateArcLength P records[i].2.2).cost+3≤13
  omega

noncomputable def buildRuntimeStateArcTable (input : PreparedRuntimeRadialGraph P) :
    Comp (∀i : Fin input.arcs.length,RuntimeStateArc P input.packing input.arcs[i]) :=
  buildDependentTable (readRuntimeStateArc P input.packing input.arcs)

theorem buildRuntimeStateArcTable_cost (input : PreparedRuntimeRadialGraph P) :
    (buildRuntimeStateArcTable P input).cost≤15*input.arcs.length := by
  rw [buildRuntimeStateArcTable,buildDependentTable_cost]
  have hs : ((List.finRange input.arcs.length).map
      (fun i => (readRuntimeStateArc P input.packing input.arcs i).cost)).sum≤13*input.arcs.length := by
    rw [← List.ofFn_eq_map,List.sum_ofFn]
    calc
      _ ≤ ∑i : Fin input.arcs.length,13 :=
        Finset.sum_le_sum (fun i _ => readRuntimeStateArc_cost P _ _ i)
      _ = _ := by simp [Nat.mul_comm]
  omega

end SSSP.Local
