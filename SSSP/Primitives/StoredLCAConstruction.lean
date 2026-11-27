import SSSP.Primitives.StoredAugmentedDepth
import SSSP.Primitives.StoredLCAFront
import SSSP.Primitives.StoredBlockRouting
import SSSP.Primitives.TreeRootArrayConstruction
import SSSP.Primitives.TreeSignCodeConstruction
import SSSP.Primitives.TreeMicroTableConstruction
import SSSP.Primitives.TreeBlockMinimumConstruction

/-! Package returned Euler, lookup, micro, root, and sparse arrays as an LCA index.
The computation retains the actual pass outputs rather than reconstructing
semantic tables after charging a budget. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

 theorem sparseTableFn_blockMinimum {n blocks : ℕ} (F : RootedForest n)
    (euler : Array (Fin n)) (B : ℕ) (blockMin : Fin blocks → Fin euler.size)
    (hblockMin_spec : ∀ b, IsEulerBlockMinimum F euler B b (blockMin b)) :
    ∀ j (b : Fin blocks), b.val+2^j ≤ blocks →
      let pos := sparseTableFn F euler blocks blockMin j b
      b.val*B ≤ pos.val ∧ pos.val < (b.val+2^j)*B ∧
      ∀ p (hp : p < euler.size), b.val*B ≤ p → p < (b.val+2^j)*B →
        F.depth euler[pos.val] ≤ F.depth euler[p] := by
  intro j
  induction j with
  | zero =>
    intro b _
    have hb := hblockMin_spec b
    refine ⟨by simpa [sparseTableFn,IsEulerBlockMinimum] using hb.1,
      by simpa [sparseTableFn,IsEulerBlockMinimum] using hb.2.1,?_⟩
    intro p hp hpl hpr
    exact hb.2.2 ⟨p,hp⟩ hpl (by simpa using hpr)
  | succ j ih =>
    intro b hb
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ j := by positivity
    have hmid : b.val + 2 ^ j < blocks := by omega
    dsimp only [sparseTableFn]
    simp only [hmid, ↓reduceDIte]
    set left := sparseTableFn F euler blocks blockMin j b
    set right := sparseTableFn F euler blocks blockMin j ⟨b.val + 2 ^ j, hmid⟩
    have hl := ih b (by omega)
    have hr := ih ⟨b.val + 2 ^ j, hmid⟩ (by dsimp; omega)
    have hle_blk : b.val * B ≤ (b.val + 2 ^ j) * B := Nat.mul_le_mul_right B (by omega)
    have hlt_blk : (b.val + 2 ^ j) * B ≤ (b.val + 2 ^ (j + 1)) * B :=
      Nat.mul_le_mul_right B (by omega)
    have heq_blk : (b.val + 2 ^ j + 2 ^ j) * B = (b.val + 2 ^ (j + 1)) * B := by rw [hpow]; ring
    refine ⟨?_, ?_, ?_⟩
    · rcases minDepthPos_eq_or F euler left right with h | h <;> rw [h]
      · exact hl.1
      · exact le_trans hle_blk hr.1
    · rcases minDepthPos_eq_or F euler left right with h | h <;> rw [h]
      · exact lt_of_lt_of_le hl.2.1 hlt_blk
      · exact heq_blk ▸ hr.2.1
    · intro p hp hp1 hp2
      by_cases hsplit : p < (b.val + 2 ^ j) * B
      · exact le_trans (minDepthPos_le_left F euler left right) (hl.2.2 p hp hp1 hsplit)
      · have hge : (b.val + 2 ^ j) * B ≤ p := by omega
        have hlt : p < (b.val + 2 ^ j + 2 ^ j) * B := by rw [heq_blk]; exact hp2
        exact le_trans (minDepthPos_le_right F euler left right) (hr.2.2 p hp hge hlt)

 theorem storedBlockSignMask_bound {n : ℕ} (F : RootedForest n)
    (tour : Array (Fin n)) (B b : ℕ) : ∀ count,
    blockSignMaskAux F tour B b count < 2^count
  | 0 => by simp [blockSignMaskAux]
  | count+1 => by
    have ih := storedBlockSignMask_bound F tour B b count
    dsimp only [blockSignMaskAux]
    have hp : 2^(count+1)=2^count+2^count := by rw [pow_succ];ring
    split_ifs <;> omega

set_option backward.isDefEq.respectTransparency true in
private def cachedLcaPosition {n B : ℕ} (cache : StoredBlockRouting n B) (p : Fin n) :
    {row : ℕ×ℕ×ℕ // row.1=p.val/B ∧ row.2.1=p.val%B ∧ row.2.2=(p.val/B)*B} := by
  have hp : p.val<cache.positions.size := cache.size_eq.symm ▸ p.isLt
  have he := cache.entry_eq p.val hp
  exact ⟨cache.positions[p.val]'hp,
    ⟨congrArg Prod.fst he,congrArg (fun row : ℕ×ℕ×ℕ=>row.2.1) he,
      congrArg (fun row : ℕ×ℕ×ℕ=>row.2.2) he⟩⟩

attribute [local irreducible] buildStoredLCAFront buildStoredBlockRouting
  buildStoredBlockMinimaWithCount buildStoredMicroTable buildStoredSparseTable
  buildStoredSignCodes buildStoredComponentRoots cachedLcaPosition

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1600000 in
set_option cleanup.letToHave false in
noncomputable def buildStoredLCA {k : ℕ} (F : RootedForest k) : Comp (LCAIndex F) := by
  let front := buildStoredLCAFront F
  let data := front.val
  let roots := buildStoredComponentRoots F
  let depths := buildStoredAugmentedDepth F
  have hsize : data.euler.size = 2*(k+1)-1 := by
    have hh := congrArg List.length data.euler_eq
    rw [eulerSubtree_length,subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last] at hh
    simpa only [Array.length_toList] using hh
  have ht : 0 < data.euler.size := by omega
  have hB : 0 < data.B := by rw [data.B_spec];exact blockParam_pos _
  let routing := buildStoredBlockRouting data.euler.size data.B (by omega : 1≤data.B)
  let blocks := routing.val.blocks
  have hblocks : blocks=(data.euler.size+data.B-1)/data.B := routing.val.blocks_eq
  have hbsize : blocks ≤ data.euler.size := by
    rw [hblocks]
    apply (Nat.div_le_iff_le_mul hB).mpr
    have hm : data.euler.size ≤ data.euler.size*data.B := by
      exact Nat.le_mul_of_pos_right _ hB
    omega
  let codes := buildStoredSignCodes F.augment data.euler data.B blocks
  let micro := buildStoredMicroTable data.B
  let minima := buildStoredBlockMinimaWithCount F.augment data.euler ht data.B hB blocks hblocks
  let logRead := Comp.emit .arrayRead (data.floorLog ⟨blocks,by omega⟩)
  let sparse := buildStoredSparseTable F.augment data.euler minima.val.val logRead.val
  have hlog : logRead.val = Nat.log 2 blocks := data.floorLog_spec _
  let index : LCAIndex F := {
    depths := depths.val
    hdepths_size := buildStoredAugmentedDepth_size F
    hdepths := buildStoredAugmentedDepth_at F
    B := data.B
    hB := data.B_spec
    compRoot := roots.val
    hcompRoot := fun v => congrFun (buildStoredComponentRoots_correct F) v
    euler := data.euler
    heuler_eq := data.euler_eq
    heuler_size := hsize
    firstPos := data.firstPos
    hfirstPos := data.firstPos_spec
    numBlocks := blocks
    hnumBlocks := hblocks
    signCode := fun b => ⟨codes.val b,by
      rw [buildStoredSignCodes_val]
      exact storedBlockSignMask_bound F.augment data.euler data.B b.val (data.B-1)⟩
    hsignCode := fun b => buildStoredSignCodes_val F.augment data.euler data.B blocks b
    microTable := micro.val.val
    hmicroTable := micro.val.property
    floorLog := data.floorLog
    hfloorLog := data.floorLog_spec
    sparseLevels := logRead.val+1
    hsparseLevels := by rw [hlog]
    sparseTable := sparse.val
    hsparseTable := by
      intro level b hb
      simpa only [sparse,buildStoredSparseTable_correct] using
        sparseTableFn_blockMinimum F.augment data.euler data.B minima.val.val
          minima.val.property level.val b hb
    positionMeta := cachedLcaPosition routing.val
  }
  exact {val := index,trace := depths.trace++front.trace++routing.trace++roots.trace++codes.trace++micro.trace++minima.trace++logRead.trace++sparse.trace}

theorem storedLCA_arithmetic_bound (n size B blocks : ℕ) (hn : 0 < n)
    (hs : size=2*n-1) (hBdef : B=blockParam n)
    (hbdef : blocks=(size+B-1)/B) :
    50*n+(12*size+6)+(26*(n-1)+1)+(4+11*(B-1))*blocks+
      (4+5*B+(3+7*B)*(B*B))*2^(B-1)+
      (8+7*(B-1))*blocks+1+(1+(11*blocks+3)*Nat.log 2 blocks) ≤ 4000*n := by
  have hB2 : 2≤B := by rw [hBdef];exact blockParam_ge_two _
  have hBpos : 0<B := by omega
  have hBsmall : B≤n+2 := by
    rw [hBdef]
    unfold blockParam
    apply max_le
    · omega
    · have hh := Nat.log_le_self 2 (n+1)
      have hd := Nat.div_le_self (Nat.log 2 (n+1)) 8
      omega
  have hsize : 0<size := by omega
  have hblocksB : blocks*B ≤ size+B-1 := by
    rw [hbdef]
    exact Nat.div_mul_le_self _ _
  have hblockspos : 1≤blocks := by
    rw [hbdef]
    apply (Nat.le_div_iff_mul_le hBpos).mpr
    omega
  have hblocks : blocks≤1+(2*n)/B := by
    rw [hbdef]
    have hh : size+B-1≤2*n+B := by omega
    have hd := Nat.div_le_div_right (c:=B) hh
    rw [Nat.add_div_right _ hBpos] at hd
    omega
  have hblocks2 : blocks≤2*n+1 := by have hh:=Nat.div_le_self (2*n) B;omega
  have hlog := Nat.log_mono_right (b:=2) hblocks2
  have hsparse : blocks*(Nat.log 2 blocks+1)≤60*(n+1) := by
    calc blocks*(Nat.log 2 blocks+1)
        ≤ (1+(2*n)/B)*(Nat.log 2 (2*n+1)+1) := Nat.mul_le_mul hblocks (by omega)
      _ ≤ 60*(n+1) := by rw [hBdef];exact blocks_mul_log_le n
  have hcubepos : 1≤B^3 := by have hh := pow_pos hBpos 3;omega
  have hBcube : B≤B^3 := by
    have hh := Nat.pow_le_pow_right (by omega : 1≤B) (by omega : 1≤3)
    simpa using hh
  have hB2cube : B*B≤B^3 := by
    have hh := Nat.pow_le_pow_right (by omega : 1≤B) (by omega : 2≤3)
    simpa [pow_two] using hh
  have hpoly : 4+5*B+(3+7*B)*(B*B) ≤ 19*B^3 := by
    nlinarith only [hBcube,hB2cube,hcubepos]
  have hpow : 2^(B-1)≤2^B := Nat.pow_le_pow_right (by omega) (by omega)
  have hm := pow_two_mul_cube_le n
  rw [← hBdef] at hm
  have hmicro : (4+5*B+(3+7*B)*(B*B))*2^(B-1) ≤ 608*(n+1) := by
    have hh := Nat.mul_le_mul hpoly hpow
    nlinarith only [hh,hm]
  have hsparse' : (11*blocks+3)*Nat.log 2 blocks ≤ 840*(n+1) := by
    have hh : (11*blocks+3)*Nat.log 2 blocks ≤ 14*(blocks*(Nat.log 2 blocks+1)) := by
      have hc := Nat.mul_le_mul_right (Nat.log 2 blocks) hblockspos
      nlinarith only [hc]
    omega
  have hbwork : (4+11*(B-1))*blocks+(8+7*(B-1))*blocks ≤ 22*(size+B) := by
    have hcoeff : 12+18*(B-1)≤22*B := by omega
    have hh := Nat.mul_le_mul_right blocks hcoeff
    have hblocksB' : blocks*B ≤ size+B := by omega
    nlinarith only [hh,hblocksB']
  omega

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1600000 in
theorem buildStoredLCA_cost_le {k : ℕ} (F : RootedForest k) :
    (buildStoredLCA F).cost ≤ 4030*(k+1) := by
  let front := buildStoredLCAFront F
  let data := front.val
  have hsize : data.euler.size=2*(k+1)-1 := by
    have hh := congrArg List.length data.euler_eq
    rw [eulerSubtree_length,subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last] at hh
    simpa only [Array.length_toList] using hh
  have ht : 0<data.euler.size := by omega
  have hB : 0<data.B := by rw [data.B_spec];exact blockParam_pos _
  let routing := buildStoredBlockRouting data.euler.size data.B (by omega : 1≤data.B)
  let blocks := routing.val.blocks
  have hblocks : blocks=(data.euler.size+data.B-1)/data.B := routing.val.blocks_eq
  have hbsize : blocks≤data.euler.size := by
    rw [hblocks]
    apply (Nat.div_le_iff_le_mul hB).mpr
    have hm := Nat.le_mul_of_pos_right data.euler.size hB
    omega
  let logRead := Comp.emit .arrayRead (data.floorLog ⟨blocks,by omega⟩)
  have hlog : logRead.val=Nat.log 2 blocks := data.floorLog_spec _
  have hd := buildStoredAugmentedDepth_cost F
  have hf := buildStoredLCAFront_cost F
  have hroute := buildStoredBlockRouting_cost data.euler.size data.B (by omega : 1≤data.B)
  have hr := buildStoredComponentRoots_cost F
  have hc := buildStoredSignCodes_cost F.augment data.euler data.B blocks
  have hm := buildStoredMicroTable_cost data.B
  have hb := buildStoredBlockMinimaWithCount_cost F.augment data.euler ht data.B hB blocks hblocks
  have hp := buildStoredSparseTable_cost F.augment data.euler
    (buildStoredBlockMinimaWithCount F.augment data.euler ht data.B hB blocks hblocks).val.val logRead.val
  have hpRhs := congrArg (fun l => 1+(11*blocks+3)*l) hlog
  have hsum := storedLCA_arithmetic_bound (k+1) data.euler.size data.B blocks
    (by omega) hsize data.B_spec hblocks
  change (buildStoredBlockMinimaWithCount F.augment data.euler ht data.B hB blocks hblocks).cost ≤
    (8+7*(data.B-1))*blocks at hb
  change (buildStoredSparseTable F.augment data.euler
    (buildStoredBlockMinimaWithCount F.augment data.euler ht data.B hB blocks hblocks).val.val logRead.val).cost ≤
    1+(11*blocks+3)*logRead.val at hp
  simp only [Nat.add_sub_cancel] at hsum
  unfold buildStoredLCA
  simp only [Comp.cost,List.length_append]
  change (buildStoredAugmentedDepth F).cost+front.cost+routing.cost+(buildStoredComponentRoots F).cost+
    (buildStoredSignCodes F.augment data.euler data.B blocks).cost+
    (buildStoredMicroTable data.B).cost+
    (buildStoredBlockMinimaWithCount F.augment data.euler ht data.B hB blocks hblocks).cost+1+
    (buildStoredSparseTable F.augment data.euler
      (buildStoredBlockMinimaWithCount F.augment data.euler ht data.B hB blocks hblocks).val.val logRead.val).cost ≤ _
  change routing.cost≤12*data.euler.size+6 at hroute
  change front.cost ≤ 56*(k+1) at hf
  omega

end SSSP.Primitives
