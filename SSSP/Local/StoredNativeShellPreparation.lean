import SSSP.Local.StoredNearForest
import SSSP.Local.NativeShellPropagation
import SSSP.Primitives.ShellGridFamilyConstruction

/-! Prepare bounded geometric grids on the actual near-component keys. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G) {input : StoredRadialCoordinateInput P}
  (data : StoredNearComponents P input) (near : StoredNearForest P)

def readStoredNearAnchor (c : Fin G.n) : Comp {a : ℝ // a=(data.minimum c).lower} :=
  Comp.emitN .arrayRead 2 ⟨(data.minimum c).lower,rfl⟩

noncomputable def buildStoredShellForest : Comp (StoredNativeShellForest P) := by
  let anchors := buildDependentTable (readStoredNearAnchor P data)
  let grids := buildStoredShellGridFamily P.logK (fun c => (anchors.val c).val)
    (fun c => (data.members.members c).size)
  have hanchor : ∀v,(anchors.val (data.components.representative v)).val=P.compAnchor v := by
    intro v
    have hfixed : data.components.representative (data.components.representative v)=data.components.representative v :=
      (data.components.representatives_mem _).mp (data.components.representative_mem v)
    exact (anchors.val _).property.trans
      ((congrArg ComponentRangeEntry.lower (data.minimum_eq_of_class hfixed)).trans (data.minimum_eq_anchor v))
  exact
    { val :=
        { forest := near.forest
          component := data.components.representative
          grids := fun c => (grids.val c).grid
          parent_near := near.parent_near
          root_anchor := near.root_anchor
          grid_eq := by
            intro v i hi
            have he := (grids.val (data.components.representative v)).exact i hi
            have he' := he.trans (congrArg (fun a : ℝ => a*((2 : ℝ)^P.logK)^i) (hanchor v))
            simpa only [RadialParams.K,Nat.cast_pow,Nat.cast_ofNat] using he'
          grid_capacity := by
            intro v p hp
            rw [(grids.val (data.components.representative v)).size_eq]
            have hd := StoredNearForest.depth_component data near p
            have hk := StoredNearForest.component_parent data near v p hp
            rw [hk] at hd
            omega }
      trace := anchors.trace++grids.trace }

theorem buildStoredShellForest_cost :
    (buildStoredShellForest P data near).cost≤(30*P.logK+37)*G.n := by
  let anchors := buildDependentTable (readStoredNearAnchor P data)
  have ha : anchors.cost=4*G.n := by
    rw [buildDependentTable_cost]
    simp_rw [readStoredNearAnchor,Comp.emitN_cost,← List.ofFn_eq_map,List.sum_ofFn]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  have hsize : (∑c : Fin G.n,(data.members.members c).size)≤G.n := by
    have h := data.members.total_size
    rw [← List.ofFn_eq_map,List.sum_ofFn] at h
    exact h.le
  have hg := buildStoredShellGridFamily_cost P.logK (fun c => (anchors.val c).val)
    (fun c => (data.members.members c).size) hsize
  unfold buildStoredShellForest
  simp only [Comp.cost,List.length_append]
  change anchors.cost+(buildStoredShellGridFamily P.logK (fun c => (anchors.val c).val)
    (fun c => (data.members.members c).size)).cost≤_
  nlinarith

end SSSP.Local
