import SSSP.Outer.OuterPartitionHierarchy
import SSSP.Outer.StoredOuterAtomTables
import SSSP.Outer.StoredOuterPartCost
import SSSP.Outer.StoredPartitionRanks
import SSSP.Local.StoredPartitionMap
import SSSP.Local.StoredPartitionLinks
import SSSP.Local.ComputedPhysicalLinks
import SSSP.Outer.PreparedOuterAtomCost

/-! Wire computed component IDs and their materialized member/arc/vertex tables
into the partition hierarchy and execute its rank construction. The cluster
family and parent/height assembly still use the semantic laminar builder;
this module does not claim to implement those remaining stages. Physical links
are copied by the implemented arc scan and its actual returned list is retained.
Atom incidence arrays and spanning trees are returned by executed constructors,
retained in the atom cache, and included in the bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) (ctx : OuterGridCtx D cert hmst)

noncomputable def buildPreparedOuterPartition : Comp (PartitionHierarchy (outerStateGraph D cert hmst)) :=
  Comp.bind (buildStoredOuterAtomTables D cert hmst ctx) fun tables =>
    let PH := (outerPartitionHierarchy D cert hmst ctx).withStoredPartMap tables.part tables.part_eq
    (buildPreparedOuterAtoms D cert hmst ctx).bindWith fun atoms hatoms =>
    let prepared := PH.withStoredAtoms atoms (hatoms.trans (buildPreparedOuterAtoms_val D cert hmst ctx))
    (buildPhysicalArcLinks (outerStateGraph D cert hmst)).bindWith fun links hlinks =>
      buildStoredPartitionRanks (prepared.withStoredLinks links
        (hlinks.trans (buildPhysicalArcLinks_val (outerStateGraph D cert hmst))))

@[simp] theorem buildPreparedOuterPartition_numParts :
    (buildPreparedOuterPartition D cert hmst ctx).val.numParts = outerNumParts D cert hmst ctx := rfl

@[simp] theorem buildPreparedOuterPartition_isAtom :
    (buildPreparedOuterPartition D cert hmst ctx).val.isAtom = outerIsAtom D cert hmst ctx := rfl

@[simp] theorem buildPreparedOuterPartition_atom :
    (buildPreparedOuterPartition D cert hmst ctx).val.atom = outerAtom D cert hmst ctx := by
  change (buildPreparedOuterAtoms D cert hmst ctx).val = outerAtom D cert hmst ctx
  exact buildPreparedOuterAtoms_val D cert hmst ctx

@[simp] theorem buildPreparedOuterPartition_c0 :
    (buildPreparedOuterPartition D cert hmst ctx).val.c0 = 2 := rfl

/-- This bound covers the implemented component/table/rank work, not the
remaining semantic construction of the laminar family and its metadata. -/
 theorem buildPreparedOuterPartition_cost :
    ((buildPreparedOuterPartition D cert hmst ctx).cost : ℝ) ≤
      (300000+20000*(treeQueryOverhead : ℝ))*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
  let PH := outerPartitionHierarchy D cert hmst ctx
  let S : ℝ := (G.m : ℝ)+(G.n : ℝ)*tau G.n
  have hτ := tau_ge_two G.n
  have hn : (1 : ℝ) ≤ G.n := by exact_mod_cast G.n_pos
  have hm : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  have hS : 1 ≤ S := by dsimp [S];nlinarith
  have hnS : (G.n : ℝ) ≤ S := by dsimp [S];nlinarith
  have hmS : (G.m : ℝ) ≤ S := by dsimp [S];nlinarith
  have hN := outerStateGraph_N_le D cert hmst
  have hM := outerStateGraph_M_le D cert hmst
  have hNR : ((outerStateGraph D cert hmst).N : ℝ) ≤ 6*(G.n : ℝ) := by exact_mod_cast hN
  have hMR : ((outerStateGraph D cert hmst).M : ℝ) ≤ 8*(G.m : ℝ)+12*(G.n : ℝ) := by exact_mod_cast hM
  have hparts : PH.numParts ≤ (outerStateGraph D cert hmst).N :=
    (outerPartConstruction D cert hmst ctx).val.size_le
  have hK := PH.K_le_two_mul_numParts
  have hKR : (PH.K : ℝ)+1 ≤ 13*S := by
    have hpR : (PH.numParts : ℝ) ≤ (outerStateGraph D cert hmst).N := by exact_mod_cast hparts
    have hkR : (PH.K : ℝ) ≤ 2*(PH.numParts : ℝ) := by exact_mod_cast hK
    nlinarith
  have hMS : ((outerStateGraph D cert hmst).M : ℝ) ≤ 20*S := by nlinarith
  have ht := buildStoredOuterAtomTables_cost D cert hmst ctx
  have hp := outerPartConstruction_cost D cert hmst ctx
  have htR : ((buildStoredOuterAtomTables D cert hmst ctx).cost : ℝ) ≤ 220400*S := by
    have hcR : ((buildStoredOuterAtomTables D cert hmst ctx).cost : ℝ) ≤
        (outerPartConstruction D cert hmst ctx).cost+
          14*(((outerStateGraph D cert hmst).N : ℝ)+(outerStateGraph D cert hmst).M) := by exact_mod_cast ht
    change ((outerPartConstruction D cert hmst ctx).cost : ℝ) ≤ 220000*S at hp
    nlinarith
  have hatomCost := buildPreparedOuterAtoms_cost_le D cert hmst ctx
  change ((buildPreparedOuterAtoms D cert hmst ctx).cost : ℝ) ≤ 40000*S at hatomCost
  have hlinks : ((buildPhysicalArcLinks (outerStateGraph D cert hmst)).cost : ℝ) ≤ 120*S := by
    rw [buildPhysicalArcLinks_cost,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith
  have hr := buildStoredPartitionRanks_cost PH
  have hrR : ((buildStoredPartitionRanks PH).cost : ℝ) ≤
      (1100*(treeQueryOverhead : ℝ)+13)*((PH.K : ℝ)+1)+
        (50*(treeQueryOverhead : ℝ)+39)*(outerStateGraph D cert hmst).M+1 := by exact_mod_cast hr
  have hQ : (0 : ℝ) ≤ treeQueryOverhead := Nat.cast_nonneg _
  have hrS : ((buildStoredPartitionRanks PH).cost : ℝ) ≤
      (16000*(treeQueryOverhead : ℝ)+1000)*S := by
    have h₁ := mul_le_mul_of_nonneg_left hKR (show 0 ≤ 1100*(treeQueryOverhead : ℝ)+13 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hMS (show 0 ≤ 50*(treeQueryOverhead : ℝ)+39 by positivity)
    nlinarith
  have hc : (buildPreparedOuterPartition D cert hmst ctx).cost =
      (buildStoredOuterAtomTables D cert hmst ctx).cost+
        ((buildPreparedOuterAtoms D cert hmst ctx).cost+
          ((buildPhysicalArcLinks (outerStateGraph D cert hmst)).cost+(buildStoredPartitionRanks PH).cost)) := by
    rw [buildPreparedOuterPartition,Comp.bind_cost',Comp.bindWith_cost,Comp.bindWith_cost]
    rw [PartitionHierarchy.withStoredLinks_eq,PartitionHierarchy.withStoredAtoms_eq,
      PartitionHierarchy.withStoredPartMap_eq]
  rw [hc,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  change _ ≤ (300000+20000*(treeQueryOverhead : ℝ))*S
  nlinarith

end SSSP.Outer
