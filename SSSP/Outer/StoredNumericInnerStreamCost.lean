import SSSP.Outer.StoredNumericEventCount
import SSSP.Outer.StoredNumericInnerStreams
import SSSP.Outer.StoredNumericGlobalTerminalCost

/-! Executed numeric event counts and block costs follow selected-MST list
cardinalities. There is no supplied event budget. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  {prep : StoredOuterGraphPreparation D cert hmst tables} {stars : PreparedNumericOuterStars prep}
  {columns : StoredNumericGridTables prep stars} {base : StoredNumericBaseWitnesses prep stars}
  (prelude : StoredNumericGridPreparation columns base) (parts : StoredNumericPartData prelude)

theorem readNumericInnerBlockCache_cost
    (cache : Fin stars.blocks.size → List (StoredNumericInnerEvent prelude parts))
    (blocks : List (Fin stars.blocks.size)) :
    (readNumericInnerBlockCache prelude parts cache blocks).cost =
      blocks.length+2*(blocks.map (fun B => (cache B).length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [readNumericInnerBlockCache,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      appendNumericInnerEvents_cost,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem buildStoredNumericInnerStream_length :
    (buildStoredNumericInnerStream prelude parts).val.events.length ≤
      ((List.finRange _).map (fun B => (stars.trees B).selection.selected.length)).sum := by
  let stream := (buildStoredNumericInnerStream prelude parts).val
  have h : ∀blocks : List (Fin stars.blocks.size),
      (blocks.flatMap stream.cache).length ≤
        (blocks.map (fun B => (stars.trees B).selection.selected.length)).sum := by
    intro blocks
    induction blocks with
    | nil => rfl
    | cons B rest ih =>
      have hb := buildNumericInnerBlock_length prelude parts B
      rw [←stream.cache_eq B] at hb
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      omega
  rw [stream.events_eq]
  exact h _

theorem buildStoredNumericInnerStream_cost :
    (buildStoredNumericInnerStream prelude parts).cost ≤
      12*stars.blocks.size+
        (245+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*
          ((List.finRange _).map (fun B => (stars.trees B).selection.selected.length)).sum := by
  let cache := buildDependentTable (buildNumericInnerBlock prelude parts)
  let blocks := List.finRange stars.blocks.size
  have hb : ∀bs : List (Fin stars.blocks.size),
      (bs.map (fun B => (buildNumericInnerBlock prelude parts B).cost)).sum ≤
        9*bs.length+(243+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*
          (bs.map (fun B => (stars.trees B).selection.selected.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      have h := buildNumericInnerBlock_cost prelude parts B
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith only [h,ih]
  have hl : ∀bs : List (Fin stars.blocks.size),
      (bs.map (fun B => (cache.val B).length)).sum ≤
        (bs.map (fun B => (stars.trees B).selection.selected.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      have h := buildNumericInnerBlock_length prelude parts B
      have he : cache.val B = (buildNumericInnerBlock prelude parts B).val :=
        buildDependentTable_val _ B
      rw [←he] at h
      simp only [List.map_cons,List.sum_cons]
      omega
  have hc : cache.cost ≤ 11*stars.blocks.size+
      (243+32*(Nat.clog 2 (outerSeparateSteps D+3)+1))*
        (blocks.map (fun B => (stars.trees B).selection.selected.length)).sum := by
    have hh := hb blocks
    simp only [blocks,List.length_finRange] at hh
    change (buildDependentTable _).cost ≤ _
    rw [buildDependentTable_cost]
    dsimp only [blocks]
    omega
  have ha := readNumericInnerBlockCache_cost prelude parts cache.val blocks
  have hh := hl blocks
  simp only [blocks,List.length_finRange] at ha
  unfold buildStoredNumericInnerStream
  simp only [Comp.cost,List.length_append]
  change cache.cost+(readNumericInnerBlockCache prelude parts cache.val blocks).cost ≤ _
  nlinarith only [hc,ha,hh]

end SSSP.Outer
