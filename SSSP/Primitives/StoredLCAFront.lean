import SSSP.Primitives.EulerTourConstruction
import SSSP.Primitives.TreeQueryTableConstruction

/-! Retain the actual Euler array, first-position array, floor-log table, and
block parameter returned by the concrete preprocessing passes. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Compute the micro-block parameter from a returned floor-log lookup. -/
def buildStoredBlockParam (k:ℕ)
    (logs:{table:Fin (2*(k+1)+1)→ℕ // ∀i,table i=Nat.log 2 i.val}) :
    Comp {B:ℕ // B=blockParam (k+1)} := by
  let read:=Comp.emit .arrayRead (logs.val ⟨k+2,by omega⟩)
  let quotient:=Comp.bind read fun log=>Comp.emit .wordShift (log/8)
  let choose:=Comp.bind quotient fun q=>
    Comp.bind (Comp.emit .wordCmp (decide (q<2))) fun small=>Comp.pure (if small then 2 else q)
  have he:choose.val=blockParam (k+1) := by
    simp only [choose,quotient,read,Comp.bind_val',Comp.emit_val,Comp.pure_val]
    rw [logs.property]
    unfold blockParam
    by_cases h:Nat.log 2 (k+2)/8<2
    · simp [h,max_eq_left (by omega:Nat.log 2 (k+2)/8≤2)]
    · simp [h,max_eq_right (by omega:2≤Nat.log 2 (k+2)/8)]
  exact {val:=⟨choose.val,he⟩,trace:=choose.trace}

theorem buildStoredBlockParam_cost (k:ℕ)
    (logs:{table:Fin (2*(k+1)+1)→ℕ // ∀i,table i=Nat.log 2 i.val}) :
    (buildStoredBlockParam k logs).cost=3 := rfl

structure StoredLCAFront {k:ℕ} (F:RootedForest k) where
  euler : Array (Fin (k+1))
  euler_eq : euler.toList=eulerSubtree F.augment (Fin.last k)
  firstPos : Fin (k+1)→Fin euler.size
  firstPos_spec : ∀v,euler[(firstPos v).val]=v
  floorLog : Fin (2*(k+1)+1)→ℕ
  floorLog_spec : ∀i,floorLog i=Nat.log 2 i.val
  B : ℕ
  B_spec : B=blockParam (k+1)

noncomputable def buildStoredLCAFront {k:ℕ} (F:RootedForest k) : Comp (StoredLCAFront F) := by
  let tourRun:=buildStoredEulerArray F
  let tour:=tourRun.val.val
  have hsize:0<tour.size := by
    have he:=congrArg List.length tourRun.val.property
    rw [eulerSubtree_length,subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last] at he
    simp only [Array.length_toList] at he
    dsimp only [tour]
    omega
  have hcover:∀v:Fin (k+1),v∈tour.toList := by
    intro v
    rw [tourRun.val.property,mem_eulerSubtree_iff]
    exact F.augment_isAncestor_last v
  let first:=buildStoredFirstPositionTable tour hsize
  let logs:=buildStoredFloorLogTable (2*(k+1))
  let block:=buildStoredBlockParam k logs.val
  exact {
    val := {
      euler := tour
      euler_eq := tourRun.val.property
      firstPos := first.val
      firstPos_spec := buildStoredFirstPositionTable_correct tour hsize hcover
      floorLog := logs.val.val
      floorLog_spec := logs.val.property
      B := block.val.val
      B_spec := block.val.property }
    trace := tourRun.trace++first.trace++logs.trace++block.trace }

theorem buildStoredLCAFront_cost {k:ℕ} (F:RootedForest k) :
    (buildStoredLCAFront F).cost≤56*(k+1) := by
  let tourRun:=buildStoredEulerArray F
  let tour:=tourRun.val.val
  have hlen:tour.size=2*(k+1)-1 := by
    have he:=congrArg List.length tourRun.val.property
    rw [eulerSubtree_length,subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last] at he
    simpa only [Array.length_toList] using he
  have hsize:0<tour.size:=by rw [hlen];omega
  have ht:=buildStoredEulerArray_cost F
  have hf:=buildStoredFirstPositionTable_cost tour hsize
  have hl:=buildStoredFloorLogTable_cost (2*(k+1))
  have hb:=buildStoredBlockParam_cost k (buildStoredFloorLogTable (2*(k+1))).val
  unfold buildStoredLCAFront
  simp only [Comp.cost,List.length_append]
  change (buildStoredEulerArray F).cost+
    (buildStoredFirstPositionTable tour hsize).cost+(buildStoredFloorLogTable (2*(k+1))).cost+
    (buildStoredBlockParam k (buildStoredFloorLogTable (2*(k+1))).val).cost≤_
  omega

end SSSP.Primitives
