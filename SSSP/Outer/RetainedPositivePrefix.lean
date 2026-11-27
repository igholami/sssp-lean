import SSSP.Local.OwnerConstructionData
import SSSP.Local.RetainedOwnerConstructionData
import SSSP.Primitives.MSTSelection
import SSSP.Local.LocalSmallBranch
import SSSP.Outer.ShortestPathCases
import SSSP.Model.CertifiedBind

/-! Retain and consume the actual MST and owner-construction outputs. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
attribute [local irreducible] buildMST growthPass buildMSTSelection
  buildRetainedOwnerConstructionData buildStoredShortestPathCase

structure RetainedPositivePrefix (H : PosGraph) where
  tree : SpanningTree H.toMultigraph
  tree_eq : tree=(buildMST H.toMultigraph H.connected H.n_pos).val
  data : OwnerConstructionData H tree ((L H.n)^64)

 theorem RetainedPositivePrefix.isMST {H : PosGraph} (out : RetainedPositivePrefix H) : out.tree.IsMST :=
  out.tree_eq.symm ▸ buildMST_isMST H.toMultigraph H.connected H.n_pos

private noncomputable def ownerPrefixOutput (H : PosGraph)
    (selected : MSTSelection H.toMultigraph H.connected H.n_pos)
    (setup : StoredShortestPathCase H.n)
    (data : OwnerConstructionData H selected.tree setup.threshold) : RetainedPositivePrefix H :=
  ⟨selected.tree,selected.tree_eq,
    cast (congrArg (OwnerConstructionData H selected.tree) setup.threshold_eq) data⟩
attribute [local irreducible] ownerPrefixOutput

private noncomputable def ownerPrefixFromSetup (H : PosGraph)
    (selected : MSTSelection H.toMultigraph H.connected H.n_pos)
    (setup : StoredShortestPathCase H.n) : Comp (RetainedPositivePrefix H) :=
  have hb : 1 ≤ setup.threshold := by
    rw [setup.threshold_eq]
    exact one_le_pow₀ (L_ge_one H.n)
  Comp.bind (buildRetainedOwnerConstructionData H selected.tree setup.threshold hb
    selected.selected selected.selected_nodup selected.selected_spec) fun data =>
    Comp.pure (ownerPrefixOutput H selected setup data)

private theorem ownerConstructionCost_congr (H : PosGraph)
    (selected : MSTSelection H.toMultigraph H.connected H.n_pos)
    (left right : ℕ) (hl : 1≤left) (hr : 1≤right) (equal : left=right) :
    (buildRetainedOwnerConstructionData H selected.tree left hl selected.selected
      selected.selected_nodup selected.selected_spec).cost=
    (buildRetainedOwnerConstructionData H selected.tree right hr selected.selected
      selected.selected_nodup selected.selected_spec).cost :=by
  cases equal
  rfl

private theorem ownerPrefixFromSetup_cost (H : PosGraph)
    (selected : MSTSelection H.toMultigraph H.connected H.n_pos)
    (setup : StoredShortestPathCase H.n) :
    (ownerPrefixFromSetup H selected setup).cost =
      (buildRetainedOwnerConstructionData H selected.tree ((L H.n)^64)
        (one_le_pow₀ (L_ge_one H.n)) selected.selected selected.selected_nodup selected.selected_spec).cost := by
  unfold ownerPrefixFromSetup
  rw [Comp.bind_cost']
  simp only [Comp.pure_cost,Nat.add_zero]
  exact ownerConstructionCost_congr H selected setup.threshold ((L H.n)^64) _ _ setup.threshold_eq

noncomputable def buildRetainedPositivePrefix (H : PosGraph) : Comp (RetainedPositivePrefix H) :=
  Comp.bind (buildMSTSelection H.toMultigraph H.connected H.n_pos) fun selected =>
  Comp.bind (buildStoredShortestPathCase H.n) fun setup =>
    ownerPrefixFromSetup H selected setup

theorem buildRetainedPositivePrefix_cost (H : PosGraph) :
 let selected := buildMSTSelection H.toMultigraph H.connected H.n_pos
 (buildRetainedPositivePrefix H).cost=selected.cost+
  (buildStoredShortestPathCase H.n).cost+
  (buildRetainedOwnerConstructionData H selected.val.tree ((L H.n)^64)
   (one_le_pow₀ (L_ge_one H.n)) selected.val.selected selected.val.selected_nodup selected.val.selected_spec).cost := by
  simp only [buildRetainedPositivePrefix, Comp.bind_cost', ownerPrefixFromSetup_cost, Nat.add_assoc]

theorem buildRetainedPositivePrefix_cost_le (H : PosGraph) :
 (buildRetainedPositivePrefix H).cost≤
  (buildMSTSelection H.toMultigraph H.connected H.n_pos).cost+8800*H.n := by
 rw [buildRetainedPositivePrefix_cost]
 have hp := buildStoredShortestPathCase_cost_linear H.n H.n_pos
 let selected := (buildMSTSelection H.toMultigraph H.connected H.n_pos).val
 have ho := buildRetainedOwnerConstructionData_cost H selected.tree ((L H.n)^64)
  (one_le_pow₀ (L_ge_one H.n)) selected.selected selected.selected_nodup selected.selected_spec
 dsimp only [selected] at ho
 omega

end SSSP.Outer
