import SSSP.Local.StoredNativeShellPreparation

/-! Assemble all radial tables from retained coordinates and macro flags. Every
stage consumes the preceding stage's returned arrays and retains its trace. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

noncomputable def buildStoredRadialTables (input : StoredRadialCoordinateInput P) :
    Comp (StoredRadialTables P) :=
  let scalars := buildStoredRadialScalars P input
  let components := buildStoredNearComponents P input scalars.val
  let near := buildStoredNearForest P components.val
  let shellForest := buildStoredShellForest P components.val near.val
  let native := buildStoredNativeShells P input shellForest.val
  { val := radialTablesFromStoredScalars P input scalars.val native.val.val native.val.property
    trace := scalars.trace++components.trace++near.trace++shellForest.trace++native.trace }

theorem buildStoredRadialTables_cost (input : StoredRadialCoordinateInput P) :
    ((buildStoredRadialTables P input).cost : ℝ)≤
      (40*(P.logK : ℝ)+200)*(G.n : ℝ)+200*(G.m : ℝ)+120*(G.n : ℝ)*tau G.n+10 := by
  let scalars := buildStoredRadialScalars P input
  let components := buildStoredNearComponents P input scalars.val
  let near := buildStoredNearForest P components.val
  let shellForest := buildStoredShellForest P components.val near.val
  let native := buildStoredNativeShells P input shellForest.val
  have hs := buildStoredRadialScalars_cost P input
  change scalars.cost=G.n*(10*P.logK+8)+31*G.m at hs
  have hsR : (scalars.cost : ℝ)=(G.n : ℝ)*(10*(P.logK : ℝ)+8)+31*(G.m : ℝ) := by exact_mod_cast hs
  have hc := buildStoredNearComponents_cost P input scalars.val G.n_pos
  change (components.cost : ℝ)≤_ at hc
  have hf := buildStoredNearForest_cost P components.val
  change near.cost≤43*G.n+27*components.val.edges.length+1 at hf
  have he : components.val.edges.length≤G.m := by
    change (collectNearEdgeIDs _ (List.finRange G.m)).val.length≤_
    rw [collectNearEdgeIDs_val]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n:=G.m))
  have hfNat : near.cost≤43*G.n+27*G.m+1 := by omega
  have hfR : (near.cost : ℝ)≤43*(G.n : ℝ)+27*(G.m : ℝ)+1 := by exact_mod_cast hfNat
  have hg := buildStoredShellForest_cost P components.val near.val
  change shellForest.cost≤(30*P.logK+37)*G.n at hg
  have hgR : (shellForest.cost : ℝ)≤(30*(P.logK : ℝ)+37)*(G.n : ℝ) := by exact_mod_cast hg
  have hn := buildStoredNativeShells_cost P input shellForest.val
  change native.cost≤59*G.n+1 at hn
  have hnR : (native.cost : ℝ)≤59*(G.n : ℝ)+1 := by exact_mod_cast hn
  have ht : (buildStoredRadialTables P input).cost=
      scalars.cost+components.cost+near.cost+shellForest.cost+native.cost := by
    simp only [buildStoredRadialTables,Comp.cost,List.length_append]
    rfl
  rw [ht,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  nlinarith [Nat.cast_nonneg (α:=ℝ) G.n,Nat.cast_nonneg (α:=ℝ) G.m]

end SSSP.Local
