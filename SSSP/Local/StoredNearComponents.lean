import SSSP.Local.StoredRadialScalarConstruction
import SSSP.Local.RuntimeTreeBlockPacking
import SSSP.Primitives.GraphComponentLabels
import SSSP.Primitives.ComponentRangeSummary

/-! Actual near-edge components, member arrays and minimum-coordinate seeds. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

def collectNearEdgeIDs (flags : Fin G.m → Bool) : List (Fin G.m) → Comp (List (Fin G.m))
  | [] => Comp.pure []
  | e::rest => Comp.bind (Comp.emit .arrayRead (flags e)) fun keep =>
    Comp.bind (Comp.emit .branch keep) fun keep =>
    Comp.bind (collectNearEdgeIDs flags rest) fun tail =>
      if keep then Comp.emit .arrayWrite (e::tail) else Comp.pure tail

theorem collectNearEdgeIDs_val (flags : Fin G.m → Bool) (edges : List (Fin G.m)) :
    (collectNearEdgeIDs flags edges).val=edges.filter flags := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [collectNearEdgeIDs,Comp.bind_val',Comp.emit_val,List.filter_cons]
    cases flags e <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_val,Comp.pure_val,ih]

theorem collectNearEdgeIDs_cost (flags : Fin G.m → Bool) (edges : List (Fin G.m)) :
    (collectNearEdgeIDs flags edges).cost≤3*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [collectNearEdgeIDs,Comp.bind_cost',Comp.emit_val,Comp.emit_cost]
    cases flags e <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

structure StoredNearComponents (input : StoredRadialCoordinateInput P) where
  edges : List (Fin G.m)
  edges_spec : ∀e,e∈edges ↔ P.isNearRadial e=true
  components : GraphComponentData G.toMultigraph edges
  ranges : Fin G.n → Option (ComponentRangeEntry G.n)
  ranges_spec : ∀c,ComponentRangeSpec components.representative input.coordinate input.coordinate
    (List.finRange G.n) c (ranges c)
  members : RuntimeMemberData components.representative

noncomputable def buildStoredNearComponents (input : StoredRadialCoordinateInput P) (scalars : StoredRadialScalars P) :
    Comp (StoredNearComponents P input) :=
  let edges := collectNearEdgeIDs (fun e => (scalars.edges e).near) (List.finRange G.m)
  let components := buildGraphComponentData G.toMultigraph edges.val
  let ranges := buildComponentRanges components.val.representative input.coordinate input.coordinate (List.finRange G.n)
  let members := buildRuntimeMemberData components.val.representative
  { val :=
      { edges := edges.val
        edges_spec := by
          intro e
          change e∈(collectNearEdgeIDs (fun e => (scalars.edges e).near) (List.finRange G.m)).val ↔ _
          rw [collectNearEdgeIDs_val]
          simp only [List.mem_filter,List.mem_finRange,true_and,StoredRadialEdgeFlags.near_eq]
        components := components.val
        ranges := ranges.val
        ranges_spec := buildComponentRanges_correct _ _ _ _
        members := members.val }
    trace := edges.trace++components.trace++ranges.trace++members.trace }

theorem buildStoredNearComponents_cost (input : StoredRadialCoordinateInput P)
    (scalars : StoredRadialScalars P) (hn : 1≤G.n) :
    ((buildStoredNearComponents P input scalars).cost : ℝ)≤
      123*(G.m : ℝ)+27*(G.n : ℝ)+120*(G.n : ℝ)*tau G.n := by
  let edges := collectNearEdgeIDs (fun e => (scalars.edges e).near) (List.finRange G.m)
  let components := buildGraphComponentData G.toMultigraph edges.val
  let ranges := buildComponentRanges components.val.representative input.coordinate input.coordinate (List.finRange G.n)
  let members := buildRuntimeMemberData components.val.representative
  have he := collectNearEdgeIDs_cost (fun e => (scalars.edges e).near) (List.finRange G.m)
  rw [List.length_finRange] at he
  have heR : (edges.cost : ℝ)≤3*(G.m : ℝ) := by exact_mod_cast he
  have hl : edges.val.length≤G.m := by
    rw [collectNearEdgeIDs_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=G.m))
  have hlR : (edges.val.length : ℝ)≤(G.m : ℝ) := by exact_mod_cast hl
  have hc := buildGraphComponentData_cost G.toMultigraph hn edges.val
  have hr := buildComponentRanges_cost components.val.representative input.coordinate input.coordinate (List.finRange G.n)
  rw [List.length_finRange] at hr
  change ranges.cost≤G.n+14*G.n at hr
  have hrNat : ranges.cost≤15*G.n := by omega
  have hrR : (ranges.cost : ℝ)≤15*(G.n : ℝ) := by exact_mod_cast hrNat
  have hm := buildRuntimeMemberData_cost components.val.representative
  change members.cost=7*G.n+5*G.n at hm
  have hmNat : members.cost=12*G.n := by omega
  have hmR : (members.cost : ℝ)=12*(G.n : ℝ) := by exact_mod_cast hmNat
  have ht : (buildStoredNearComponents P input scalars).cost=edges.cost+components.cost+ranges.cost+members.cost := by
    simp only [buildStoredNearComponents,Comp.cost,List.length_append]
    rfl
  rw [ht,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  change (components.cost : ℝ)≤_ at hc
  nlinarith

namespace StoredNearComponents
variable {P} {input : StoredRadialCoordinateInput P} (data : StoredNearComponents P input)

theorem edges_toFinset : data.edges.toFinset=P.nearEdgeSet := by
  ext e
  simp only [List.mem_toFinset,data.edges_spec,RadialParams.nearEdgeSet,Finset.mem_filter,
    Finset.mem_univ,true_and]

theorem class_iff (v w : Fin G.n) :
    data.components.representative v=data.components.representative w ↔ w∈P.nearComp v := by
  rw [data.components.same_iff,data.edges_toFinset]
  simp only [RadialParams.nearComp,Finset.mem_filter,Finset.mem_univ,true_and]

theorem range_present (v : Fin G.n) : (data.ranges (data.components.representative v)).isSome=true := by
  have hs := data.ranges_spec (data.components.representative v)
  cases hr : data.ranges (data.components.representative v) with
  | none => rw [hr] at hs;exact False.elim (hs v (List.mem_finRange v) rfl)
  | some entry => rfl

def minimum (v : Fin G.n) : ComponentRangeEntry G.n :=
  (data.ranges (data.components.representative v)).get (data.range_present v)

theorem minimum_properties (v : Fin G.n) :
    ComponentRangeSpec data.components.representative input.coordinate input.coordinate (List.finRange G.n)
      (data.components.representative v) (some (data.minimum v)) := by
  rw [show some (data.minimum v)=data.ranges (data.components.representative v) from Option.some_get (data.range_present v)]
  exact data.ranges_spec _

theorem minimum_eq_of_class {v w : Fin G.n}
    (h : data.components.representative v=data.components.representative w) : data.minimum v=data.minimum w := by
  apply Option.some.inj
  exact (Option.some_get (data.range_present v)).trans
    ((congrArg data.ranges h).trans (Option.some_get (data.range_present w)).symm)

theorem minimum_eq_anchor (v : Fin G.n) : (data.minimum v).lower=P.compAnchor v := by
  have hs := data.minimum_properties v
  have hvalue : (data.minimum v).lower=P.coord (data.minimum v).seed :=
    hs.2.2.1.trans (input.coordinate_eq _)
  have hmin : ∀w,data.components.representative w=data.components.representative v →
      (data.minimum v).lower≤P.coord w := by
    intro w hw
    exact (hs.2.2.2.1 w (List.mem_finRange w) hw).trans_eq (input.coordinate_eq w)
  have hseed : (data.minimum v).seed∈P.nearComp v :=
    (data.class_iff v _).mp hs.2.1.symm
  by_cases hv : 0 < P.coord v
  · have hl : (data.minimum v).lower≤P.compAnchor v := by
      unfold RadialParams.compAnchor
      rw [dif_pos hv]
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((P.nearComp v).image P.coord) _)
      rw [← he]
      exact hmin w ((data.class_iff v w).mpr hw).symm
    have hu : P.compAnchor v≤(data.minimum v).lower := by
      rw [hvalue]
      unfold RadialParams.compAnchor
      rw [dif_pos hv]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hseed)
    exact le_antisymm hl hu
  · have hz : P.coord v=0 := le_antisymm (le_of_not_gt hv) (P.coord_nonneg v)
    have hl := hmin v rfl
    rw [hz] at hl
    have hn : 0≤(data.minimum v).lower := by rw [hvalue];exact P.coord_nonneg _
    have hm : (data.minimum v).lower=0 := le_antisymm hl hn
    simpa only [RadialParams.compAnchor,dif_neg hv] using hm

theorem seed_anchor (v : Fin G.n) : P.coord (data.minimum v).seed=P.compAnchor (data.minimum v).seed := by
  have hs := data.minimum_properties v
  have he := data.minimum_eq_of_class hs.2.1
  rw [← data.minimum_eq_anchor,he]
  exact ((hs.2.2.1).trans (input.coordinate_eq _)).symm

end StoredNearComponents
end SSSP.Local
