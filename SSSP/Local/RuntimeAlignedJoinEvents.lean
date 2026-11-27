import SSSP.Local.RuntimeAlignedJoinStream
import SSSP.Local.RuntimeMiddleJoinStreamCost
import SSSP.Local.ClassifiedEventCopies

/-! Dense block-cache construction and one concatenation of the actual aligned
class streams. Each block list is copied once; no global real sort is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
  {k : ℕ} (endpoint : Fin computed.prepared.packing.arrays.inverse.size → Fin k)

noncomputable def readRuntimeAlignedJoinCache
    (cache : Fin computed.prepared.partition.size → List (ClassifiedJoinRecord p.grid.grid k)) :
    List (Fin computed.prepared.partition.size) → Comp (List (ClassifiedJoinRecord p.grid.grid k))
  | [] => Comp.pure []
  | B::rest => Comp.bind (Comp.emit .arrayRead (cache B)) fun head =>
      Comp.bind (readRuntimeAlignedJoinCache cache rest) fun tail => appendClassifiedEvents head tail

@[simp] theorem readRuntimeAlignedJoinCache_val
    (cache : Fin computed.prepared.partition.size → List (ClassifiedJoinRecord p.grid.grid k))
    (blocks : List (Fin computed.prepared.partition.size)) :
    (readRuntimeAlignedJoinCache p cache blocks).val=blocks.flatMap cache := by
  induction blocks with
  | nil => rfl
  | cons B rest ih => simp only [readRuntimeAlignedJoinCache,Comp.bind_val',Comp.emit_val,
      appendClassifiedEvents_val,ih,List.flatMap_cons]

 theorem readRuntimeAlignedJoinCache_cost
    (cache : Fin computed.prepared.partition.size → List (ClassifiedJoinRecord p.grid.grid k))
    (blocks : List (Fin computed.prepared.partition.size)) :
    (readRuntimeAlignedJoinCache p cache blocks).cost=blocks.length+
      2*(blocks.map (fun B => (cache B).length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    simp only [readRuntimeAlignedJoinCache,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      appendClassifiedEvents_cost,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

noncomputable def buildRuntimeAlignedJoinEvents (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    Comp (List (ClassifiedJoinRecord p.grid.grid k)) :=
  Comp.bind (buildDependentTable (buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge)) fun cache =>
    readRuntimeAlignedJoinCache p cache (List.finRange _)

 theorem buildRuntimeAlignedJoinEvents_length (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildRuntimeAlignedJoinEvents p prelude endpoint hmst hlarge).val.length ≤
      computed.prepared.packing.arrays.inverse.size := by
  let cache := buildDependentTable (buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge)
  have h : ∀bs : List (Fin computed.prepared.partition.size),
      (bs.flatMap cache.val).length ≤ (bs.map (fun B => (computed.trees B).selected.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      have hb := buildRuntimeAlignedBlockEvents_length p prelude endpoint hmst hlarge B
      have he : cache.val B=(buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge B).val :=
        buildDependentTable_val _ B
      rw [←he] at hb
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      omega
  have hh := h (List.finRange _)
  have hs := runtimeSelectedBlock_length_sum_le (computed := computed)
  unfold buildRuntimeAlignedJoinEvents
  rw [Comp.bind_val',readRuntimeAlignedJoinCache_val]
  exact hh.trans hs

 theorem buildRuntimeAlignedJoinEvents_cost (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n) :
    (buildRuntimeAlignedJoinEvents p prelude endpoint hmst hlarge).cost ≤
      7*computed.prepared.partition.size+
        (55+32*(Nat.clog 2 (26*L G.n+2)+1))*computed.prepared.packing.arrays.inverse.size := by
  let blocks := List.finRange computed.prepared.partition.size
  let cache := buildDependentTable (buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge)
  have hb : ∀bs : List (Fin computed.prepared.partition.size),
      (bs.map (fun B => (buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge B).cost)).sum ≤
        4*bs.length+(53+32*(Nat.clog 2 (26*L G.n+2)+1))*
          (bs.map (fun B => (computed.trees B).selected.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      have h := buildRuntimeAlignedBlockEvents_cost p prelude endpoint hmst hlarge B
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have hl : ∀bs : List (Fin computed.prepared.partition.size),
      (bs.map (fun B => (cache.val B).length)).sum ≤
        (bs.map (fun B => (computed.trees B).selected.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons B rest ih =>
      have h := buildRuntimeAlignedBlockEvents_length p prelude endpoint hmst hlarge B
      have he : cache.val B=(buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge B).val :=
        buildDependentTable_val _ B
      rw [←he] at h
      simp only [List.map_cons,List.sum_cons]
      omega
  have hc : cache.cost ≤ 6*computed.prepared.partition.size+
      (53+32*(Nat.clog 2 (26*L G.n+2)+1))*
        (blocks.map (fun B => (computed.trees B).selected.length)).sum := by
    have h := hb blocks
    simp only [blocks,List.length_finRange] at h
    change (buildDependentTable _).cost ≤ _
    rw [buildDependentTable_cost]
    dsimp only [blocks]
    omega
  have ha := readRuntimeAlignedJoinCache_cost p cache.val blocks
  have hlen := hl blocks
  have hs := runtimeSelectedBlock_length_sum_le (computed := computed)
  have hm := Nat.mul_le_mul_left (53+32*(Nat.clog 2 (26*L G.n+2)+1)) hs
  simp only [blocks,List.length_finRange] at ha
  unfold buildRuntimeAlignedJoinEvents
  rw [Comp.bind_cost']
  change cache.cost+(readRuntimeAlignedJoinCache p cache.val blocks).cost ≤ _
  dsimp only [blocks] at *
  nlinarith

end SSSP.Local
