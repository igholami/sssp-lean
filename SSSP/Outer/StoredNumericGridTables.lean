import SSSP.Outer.PreparedNumericOuterStars
import SSSP.Outer.OuterGridTables

/-! Read ordinary state columns and native block IDs from retained arrays, then
execute witnessed per-block minima and state counts on returned block IDs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  (prep : StoredOuterGraphPreparation D cert hmst tables) (stars : PreparedNumericOuterStars prep)

abbrev numericOrdinaryID (i : Fin prep.ordinary.packing.arrays.inverse.size) : Fin prep.special.size :=
  Fin.castAdd (prep.special.special.inverse.size+prep.special.special.inverse.size) i

 theorem numericOrdinaryID_eq (z : StateVertex (outerRadialParams D cert hmst)) :
    numericOrdinaryID prep (prep.ordinary.packing.index z)=prep.special.index (.ord z) := by
  apply Fin.ext
  exact (StoredAugmentedStatePacking.ordinary_val prep.ordinary prep.special z).symm

 theorem numericOrdinaryID_eq_state (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    numericOrdinaryID prep i=prep.special.index (.ord (prep.ordinary.packing.index.symm i)) := by
  simpa only [Equiv.apply_symm_apply] using numericOrdinaryID_eq prep (prep.ordinary.packing.index.symm i)

noncomputable def readNumericOrdinaryBlock (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    Comp (Fin stars.blocks.size) := Comp.emit .arrayRead (stars.blocks.stateBlock (numericOrdinaryID prep i))
noncomputable def readNumericNativeBlock (v : Fin G.n) : Comp (Fin stars.blocks.size) :=
  Comp.bind (Comp.emit .arrayRead (prep.radial.nativeEntry v)) fun id => Comp.emit .arrayRead (stars.blocks.stateBlock id)
noncomputable def readNumericOrdinaryTheta (i : Fin prep.ordinary.packing.arrays.inverse.size) : Comp (WithTop ℝ) :=
  Comp.emit .arrayRead (stars.values.threshold (numericOrdinaryID prep i))
noncomputable def readNumericOrdinaryRadius (i : Fin prep.ordinary.packing.arrays.inverse.size) : Comp (WithTop ℝ) :=
  Comp.bind (Comp.emit .arrayRead (prep.ordinary.physical i)) fun v =>
    Comp.bind (Comp.emit .arrayRead (D.r v)) fun radius => Comp.pure (radius : WithTop ℝ)

@[simp] theorem readNumericOrdinaryBlock_val (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericOrdinaryBlock prep stars i).val=stars.blocks.stateBlock (numericOrdinaryID prep i) := rfl
@[simp] theorem readNumericNativeBlock_val (v : Fin G.n) :
    (readNumericNativeBlock prep stars v).val=stars.blocks.stateBlock (prep.radial.nativeEntry v) := rfl
@[simp] theorem readNumericOrdinaryTheta_val (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericOrdinaryTheta prep stars i).val=stars.values.threshold (numericOrdinaryID prep i) := rfl
@[simp] theorem readNumericOrdinaryRadius_val (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericOrdinaryRadius prep i).val=(D.r (prep.ordinary.physical i) : WithTop ℝ) := rfl
@[simp] theorem readNumericOrdinaryBlock_cost (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericOrdinaryBlock prep stars i).cost=1 := rfl
@[simp] theorem readNumericNativeBlock_cost (v : Fin G.n) :
    (readNumericNativeBlock prep stars v).cost=2 := rfl
@[simp] theorem readNumericOrdinaryTheta_cost (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericOrdinaryTheta prep stars i).cost=1 := rfl
@[simp] theorem readNumericOrdinaryRadius_cost (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericOrdinaryRadius prep i).cost=2 := rfl

structure StoredNumericGridTables where
  ordinaryBlock : Fin prep.ordinary.packing.arrays.inverse.size → Fin stars.blocks.size
  ordinaryBlock_eq : ∀i,ordinaryBlock i=stars.blocks.stateBlock (numericOrdinaryID prep i)
  nativeBlock : Fin G.n → Fin stars.blocks.size
  nativeBlock_eq : ∀v,nativeBlock v=stars.blocks.stateBlock (prep.radial.nativeEntry v)
  theta : Fin prep.ordinary.packing.arrays.inverse.size → WithTop ℝ
  theta_eq : ∀i,theta i=stars.values.threshold (numericOrdinaryID prep i)
  radius : Fin prep.ordinary.packing.arrays.inverse.size → WithTop ℝ
  radius_eq : ∀i,radius i=(D.r (prep.ordinary.physical i) : WithTop ℝ)
  minimum : Fin (stars.blocks.size+1) → WitnessedMinimum (Fin prep.ordinary.packing.arrays.inverse.size)
  minimum_eq : minimum=(buildStateArgminTable (fun i => (ordinaryBlock i).castSucc) theta).val
  scale : Fin (stars.blocks.size+1) → WitnessedMinimum (Fin prep.ordinary.packing.arrays.inverse.size)
  scale_eq : scale=(buildStateArgminTable (fun i => (ordinaryBlock i).castSucc) radius).val
  counts : Fin (stars.blocks.size+1) → ℕ
  counts_eq : counts=(countIndexedStates (fun i => (ordinaryBlock i).castSucc)
    (List.finRange prep.ordinary.packing.arrays.inverse.size) (fun _ => 0)).val

namespace StoredNumericGridTables
variable (out : StoredNumericGridTables prep stars)
 theorem ordinaryBlock_state_eq (z : StateVertex (outerRadialParams D cert hmst)) :
    out.ordinaryBlock (prep.ordinary.packing.index z)=stars.blocks.stateBlock (prep.special.index (.ord z)) := by
  rw [out.ordinaryBlock_eq,numericOrdinaryID_eq]
 theorem nativeBlock_state_eq (v : Fin G.n) :
    out.nativeBlock v=stars.blocks.stateBlock (prep.special.index (.ord ((outerRadialParams D cert hmst).inNativeState v))) := by
  rw [out.nativeBlock_eq,prep.radial.native_eq]
 theorem theta_state_eq (z : StateVertex (outerRadialParams D cert hmst)) :
    out.theta (prep.ordinary.packing.index z)=augTheta D cert hmst (.ord z) := by
  rw [out.theta_eq,numericOrdinaryID_eq,stars.values.threshold_eq]
 theorem radius_state_eq (z : StateVertex (outerRadialParams D cert hmst)) :
    out.radius (prep.ordinary.packing.index z)=(D.r ((outerRadialParams D cert hmst).statePhys z) : WithTop ℝ) := by
  rw [out.radius_eq,prep.ordinary.physical_eq,Equiv.symm_apply_apply]
end StoredNumericGridTables

noncomputable def buildStoredNumericGridTables : Comp (StoredNumericGridTables prep stars) := by
  let block := buildDependentTable (readNumericOrdinaryBlock prep stars)
  let native := buildDependentTable (readNumericNativeBlock prep stars)
  let theta := buildDependentTable (readNumericOrdinaryTheta prep stars)
  let radius := buildDependentTable (readNumericOrdinaryRadius prep)
  let minimum := buildStateArgminTable (fun i => (block.val i).castSucc) theta.val
  let scale := buildStateArgminTable (fun i => (block.val i).castSucc) radius.val
  let zero := Comp.emitN .arrayWrite (stars.blocks.size+1) (fun _ : Fin (stars.blocks.size+1) => (0:ℕ))
  let counts := countIndexedStates (fun i => (block.val i).castSucc)
    (List.finRange prep.ordinary.packing.arrays.inverse.size) zero.val
  exact {
    val := ⟨block.val,(fun i => by rw [buildDependentTable_val,readNumericOrdinaryBlock_val]),
      native.val,(fun v => by rw [buildDependentTable_val,readNumericNativeBlock_val]),
      theta.val,(fun i => by rw [buildDependentTable_val,readNumericOrdinaryTheta_val]),
      radius.val,(fun i => by rw [buildDependentTable_val,readNumericOrdinaryRadius_val]),
      minimum.val,rfl,scale.val,rfl,counts.val,rfl⟩
    trace := block.trace++native.trace++theta.trace++radius.trace++minimum.trace++scale.trace++zero.trace++counts.trace }

 theorem buildStoredNumericGridTables_cost :
    (buildStoredNumericGridTables prep stars).cost≤
      66*prep.ordinary.packing.arrays.inverse.size+4*G.n+3*(stars.blocks.size+1)+2 := by
  have hblock : (buildDependentTable (readNumericOrdinaryBlock prep stars)).cost=3*prep.ordinary.packing.arrays.inverse.size := by
    rw [buildDependentTable_cost]
    simp only [readNumericOrdinaryBlock_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  have hnative : (buildDependentTable (readNumericNativeBlock prep stars)).cost=4*G.n := by
    rw [buildDependentTable_cost]
    simp only [readNumericNativeBlock_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  have htheta : (buildDependentTable (readNumericOrdinaryTheta prep stars)).cost=3*prep.ordinary.packing.arrays.inverse.size := by
    rw [buildDependentTable_cost]
    simp only [readNumericOrdinaryTheta_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  have hradius : (buildDependentTable (readNumericOrdinaryRadius prep)).cost=4*prep.ordinary.packing.arrays.inverse.size := by
    rw [buildDependentTable_cost]
    simp only [readNumericOrdinaryRadius_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  let block := buildDependentTable (readNumericOrdinaryBlock prep stars)
  let theta := buildDependentTable (readNumericOrdinaryTheta prep stars)
  let radius := buildDependentTable (readNumericOrdinaryRadius prep)
  have hm := buildStateArgminTable_cost (fun i => (block.val i).castSucc) theta.val
  have hs := buildStateArgminTable_cost (fun i => (block.val i).castSucc) radius.val
  have hc := countIndexedStates_cost (fun i => (block.val i).castSucc)
    (List.finRange prep.ordinary.packing.arrays.inverse.size) (fun _ => (0:ℕ))
  rw [List.length_finRange] at hc
  unfold buildStoredNumericGridTables
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change (buildDependentTable (readNumericOrdinaryBlock prep stars)).cost+
    (buildDependentTable (readNumericNativeBlock prep stars)).cost+
    (buildDependentTable (readNumericOrdinaryTheta prep stars)).cost+
    (buildDependentTable (readNumericOrdinaryRadius prep)).cost+
    (buildStateArgminTable (fun i => (block.val i).castSucc) theta.val).cost+
    (buildStateArgminTable (fun i => (block.val i).castSucc) radius.val).cost+(stars.blocks.size+1)+
    (countIndexedStates (fun i => (block.val i).castSucc) (List.finRange prep.ordinary.packing.arrays.inverse.size) (fun _ => 0)).cost≤_
  omega
end SSSP.Outer
