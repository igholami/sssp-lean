import SSSP.Primitives.StoredLCAFront
import SSSP.Primitives.TreeMarkingConstruction
import SSSP.Primitives.TreeLocalLayoutArray
import SSSP.Primitives.TreeShapeTableConstruction
import SSSP.Primitives.TreeLadderConstruction
import SSSP.Primitives.TreeMarkedJumpCost

/-! Retain actual marked-tree preprocessing arrays in the public LA interface. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def buildStoredLA {k : ℕ} (F : RootedForest k) : Comp (LAIndex F) := by
  let logs := buildStoredFloorLogTable (2*(k+1))
  let block := buildStoredBlockParam k logs.val
  let B := block.val.val
  have hB : 0<B := by
    change 0<block.val.val
    rw [block.val.property]
    exact blockParam_pos _
  let marked := buildStoredMarkedTable F B
  let tops := buildStoredCompTop F B marked.val
  let parents := buildStoredCompParents F tops.val.val (List.finRange (k+1)) (fun _ => Fin.last k)
  let unmarked := buildStoredUnmarkedInput F B marked.val
  let layout := buildStoredLocalLayoutArray F B hB unmarked.val marked.val tops.val
  let shapes := buildStoredShapeTable B hB
  let heightData := buildStoredHeights F.augment
  let height : {table : Fin (k+1) → ℕ // ∀ v,table v=treeHeight F.augment v} :=
    ⟨fun v => (heightData.val.val v).1,fun v => congrArg Prod.fst (heightData.val.property v)⟩
  let heavy : {table : Fin (k+1) → Option (Fin (k+1)) // ∀ v,table v=heavyChild F.augment v} :=
    ⟨fun v => (heightData.val.val v).2,fun v => congrArg Prod.snd (heightData.val.property v)⟩
  let paths := buildStoredPathTops F.augment heavy
  let ladders := buildStoredLadders F.augment height heavy
  let positions := fillStoredLadderPositions F.augment height.val paths.val.val
    (List.finRange (k+1)) (fun _ => 0)
  let levels := Comp.bind (Comp.emit .arrayRead (logs.val.val ⟨k+2,by omega⟩)) fun log =>
    Comp.emit .wordAdd (log+1)
  have hlevels : levels.val=Nat.log 2 (k+2)+1 := by
    simp only [levels,Comp.bind_val',Comp.emit_val,logs.val.property]
  let jumps := buildStoredMarkedJumpRowsWithLevels F marked.val.val levels.val
  let index : LAIndex F := {
    B := B
    hB := block.val.property
    marked := marked.val.val
    hmarked := marked.val.property
    compTopArr := tops.val.val
    hcompTop := tops.val.property
    compMarkedPar := parents.val
    hcompMarkedPar := by
      intro v hv
      have hv' : isMarked F B v=false := (marked.val.property v).symm.trans hv
      obtain ⟨p,hp,hm⟩ := (compTop_spec F B v hv').2.2.1
      have hparents : parents.val v=p := by
        simp only [parents,buildStoredCompParents_val,List.mem_finRange,ite_true,
          tops.val.property,hp,Option.getD_some]
      constructor
      · rw [tops.val.property,hparents]
        exact hp
      · rw [hparents,marked.val.property]
        exact hm
    shapeCode := layout.val.val.codes
    hshapeCode := by
      intro u hu ha
      exact (layout.val.property u (queriedComponent_isTop F B marked.val tops.val u ha)).1
    localIdx := layout.val.val.localIndex
    hlocalIdx := storedLocalIndex_correct F B marked.val tops.val layout.val
    localToGlobal := layout.val.val.localToGlobal
    hlocalToGlobal := by
      intro u ha i hi
      exact storedLocalToGlobal_correct F B layout.val u
        (queriedComponent_isTop F B marked.val tops.val u ha) i hi
    shapeTable := shapes.val.val
    hshapeTable := shapes.val.property
    floorLog := fun i => logs.val.val ⟨i.val,by have hi:=i.isLt;omega⟩
    hfloorLog := fun i => logs.val.property _
    jumpLevels := levels.val
    hjumpLevels := hlevels
    jumpTable := fun v i => jumps.val.val v i
    hjumpTable := fun v hv i => jumps.val.property v hv _
    pathTopArr := paths.val.val
    hpathTop := paths.val.property
    ladder := ladders.val.val
    hladder := ladders.val.property
    ladderPos := positions.val
    hladderPos := by
      intro v
      simp only [positions,fillStoredLadderPositions_val,List.mem_finRange,ite_true,height.property] }
  exact {
    val := index
    trace := logs.trace++block.trace++marked.trace++tops.trace++parents.trace++unmarked.trace++
      layout.trace++shapes.trace++heightData.trace++paths.trace++ladders.trace++positions.trace++
      levels.trace++jumps.trace }

theorem storedLAShape_cost_linear (n B : ℕ) (hn : 0<n) (hB : B=blockParam n) :
    (4+24*B+25*(B*B))*2^(2*B)≤13824*n := by
  have hB2 : 2≤B := by rw [hB];exact blockParam_ge_two _
  have hBcube : B≤B^3 := by
    have hh := Nat.pow_le_pow_right (by omega : 1≤B) (by omega : 1≤3)
    simpa using hh
  have hB2cube : B*B≤B^3 := by
    have hh := Nat.pow_le_pow_right (by omega : 1≤B) (by omega : 2≤3)
    simpa [pow_two] using hh
  have hcubepos : 1≤B^3 := by have hh:=pow_pos (by omega : 0<B) 3;omega
  have hpoly : 4+24*B+25*(B*B)≤54*B^3 := by nlinarith only [hBcube,hB2cube,hcubepos]
  have hprod := Nat.mul_le_mul_right (2^(2*B)) hpoly
  have hp := pow_four_mul_cube_le n
  rw [← hB] at hp
  have hn' : n+1≤2*n := by omega
  nlinarith only [hprod,hp,hn']

theorem buildStoredLA_cost_le {k : ℕ} (F : RootedForest k) :
    (buildStoredLA F).cost≤20000*(k+1) := by
  let logs := buildStoredFloorLogTable (2*(k+1))
  let block := buildStoredBlockParam k logs.val
  let B := block.val.val
  have hB : 0<B := by
    change 0<block.val.val
    rw [block.val.property]
    exact blockParam_pos _
  let marked := buildStoredMarkedTable F B
  let tops := buildStoredCompTop F B marked.val
  let parents := buildStoredCompParents F tops.val.val (List.finRange (k+1)) (fun _ => Fin.last k)
  let unmarked := buildStoredUnmarkedInput F B marked.val
  let layout := buildStoredLocalLayoutArray F B hB unmarked.val marked.val tops.val
  let shapes := buildStoredShapeTable B hB
  let heightData := buildStoredHeights F.augment
  let height : {table : Fin (k+1) → ℕ // ∀ v,table v=treeHeight F.augment v} :=
    ⟨fun v => (heightData.val.val v).1,fun v => congrArg Prod.fst (heightData.val.property v)⟩
  let heavy : {table : Fin (k+1) → Option (Fin (k+1)) // ∀ v,table v=heavyChild F.augment v} :=
    ⟨fun v => (heightData.val.val v).2,fun v => congrArg Prod.snd (heightData.val.property v)⟩
  let paths := buildStoredPathTops F.augment heavy
  let ladders := buildStoredLadders F.augment height heavy
  let positions := fillStoredLadderPositions F.augment height.val paths.val.val
    (List.finRange (k+1)) (fun _ => 0)
  let levels := Comp.bind (Comp.emit .arrayRead (logs.val.val ⟨k+2,by omega⟩)) fun log =>
    Comp.emit .wordAdd (log+1)
  have hlevels : levels.val=Nat.log 2 (k+2)+1 := by
    simp only [levels,Comp.bind_val',Comp.emit_val,logs.val.property]
  let jumps := buildStoredMarkedJumpRowsWithLevels F marked.val.val levels.val
  have hlogs := buildStoredFloorLogTable_cost (2*(k+1))
  have hblock := buildStoredBlockParam_cost k logs.val
  have hmarked := buildStoredMarkedTable_cost F B
  have htops := buildStoredCompTop_cost F B marked.val
  have hparents := buildStoredCompParents_cost F tops.val.val (List.finRange (k+1)) (fun _ => Fin.last k)
  have hunmarked := buildStoredUnmarkedInput_cost F B marked.val
  have hlayout := buildStoredLocalLayoutArray_cost F B hB unmarked.val marked.val tops.val
  have hshapes := buildStoredShapeTable_cost B hB
  have hshapeLinear := storedLAShape_cost_linear (k+1) B (by omega) block.val.property
  have hheight := buildStoredHeights_cost F.augment
  have hpaths := buildStoredPathTops_cost F.augment heavy
  have hladders := buildStoredLadders_cost F.augment height heavy
  have hpositions := fillStoredLadderPositions_cost F.augment height.val paths.val.val
    (List.finRange (k+1)) (fun _ => 0)
  have hjumps := buildStoredMarkedJumpRowsWithLevels_cost F B block.val.property marked.val.val marked.val.property levels.val hlevels
  have hlevelsCost : levels.cost=2 := rfl
  change logs.cost≤6*(2*(k+1)+1) at hlogs
  change block.cost=3 at hblock
  change marked.cost≤41*(k+1)+1 at hmarked
  change tops.cost≤27*(k+1)+1 at htops
  change parents.cost=4*(List.finRange (k+1)).length at hparents
  change unmarked.cost≤12*(k+1) at hunmarked
  change layout.cost≤42*(k+1) at hlayout
  change shapes.cost≤(4+24*B+25*(B*B))*2^(2*B) at hshapes
  change heightData.cost≤40*(k+1)+1 at hheight
  change paths.cost≤27*(k+1)+1 at hpaths
  change ladders.cost≤21*(k+1) at hladders
  change positions.cost=9*(List.finRange (k+1)).length at hpositions
  change jumps.cost≤500*(k+1) at hjumps
  simp only [List.length_finRange] at hparents hpositions
  unfold buildStoredLA
  simp only [Comp.cost,List.length_append]
  change logs.cost+block.cost+marked.cost+tops.cost+parents.cost+unmarked.cost+
    layout.cost+shapes.cost+heightData.cost+paths.cost+ladders.cost+positions.cost+
    levels.cost+jumps.cost≤_
  omega

end SSSP.Primitives
