import SSSP.Outer.OwnerCoordinateHierarchy
import SSSP.Auxiliary.OwnerRuntimeCost
import SSSP.Auxiliary.StoredPhysicalFront
import SSSP.Auxiliary.OwnerCompanionConstruction
import SSSP.Auxiliary.AuxiliaryEdgeConstruction
import SSSP.Auxiliary.AuxiliaryTreeMembership
import SSSP.Auxiliary.StoredLocalBundleCost
import SSSP.Auxiliary.OwnerCoordinateInputs
import SSSP.Primitives.StoredTreeRooting
import SSSP.Primitives.StoredGraphBuilders
import SSSP.Primitives.SelectedEdgeLists

/-! # Algorithm 7 / Lemma 7.9: computed owner coordinates

The owner-coordinate provider executes the complete Section 7 preprocessing
and scheduler on the doubled-by-`2^7` input. Every array it consumes is the
value of a bound traced computation:

* the auxiliary vertex cache, the original-weight companion radii and the
  auxiliary companion radii (`buildOwnerCompanionConstruction`);
* the auxiliary edge tables, retained auxiliary edge/incidence arrays
  (`constructAuxiliaryGraph`);
* the auxiliary root radii (`buildAuxiliaryRootRadii`);
* auxiliary spanning-tree membership, its edge list, the BFS parent and
  depth arrays (`buildAuxiliaryTreeMembership`, `collectSelectedFlags`,
  `buildStoredRootedTree`; its edge-search network reads the auxiliary
  endpoints, which `buildStoredEdgeNetwork_eq` identifies with the retained
  endpoint arrays of `constructAuxiliaryGraph`);
* the physical owner preprocessing (`buildStoredPhysicalOwnerPreprocessing`),
  the tree-query index and the projection array;
* finally the owner scheduler and coordinate copy
  (`computeOwnerCoordinatesFromRuntime`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary

/-- The rooted forest view of a rooted tree. -/
def forestOfRootedTree {n : ℕ} (t : RootedTree n) : RootedForest n where
  parent := t.parent
  depth := t.depth
  depth_root := t.depth_root
  depth_parent := t.depth_parent

/-- Transport a tree-query index along an equality of forests, keeping the trace. -/
def castTreeQueries {n : ℕ} {F F' : RootedForest n} (h : F' = F)
    (run : Comp (TreeQueryIndex F')) : Comp (TreeQueryIndex F) :=
  ⟨h ▸ run.val,run.trace⟩

@[simp] theorem castTreeQueries_cost {n : ℕ} {F F' : RootedForest n} (h : F' = F)
    (run : Comp (TreeQueryIndex F')) : (castTreeQueries h run).cost = run.cost := rfl

section Provider
variable (G0 : PosGraph) {T : SpanningTree (scaledPosGraph G0 7).toMultigraph}
  (hmst : T.IsMST) {b : ℕ}
  (data : OwnerConstructionData (scaledPosGraph G0 7) T b)
  (cert : RouteCertificate (projectedPivotGraph data.decomp))
  (exponent : ℕ) (hP : cert.P = (2:ℝ)^exponent)

/-- Auxiliary spanning-tree edge IDs read from the computed membership array. -/
noncomputable def buildAuxTreeEdgeList {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (flags : {flags : Fin (auxGraph D cert).m → Bool // ∀ e, flags e = true ↔ e ∈ (auxMST D cert).edges}) :
    Comp {edges : List (Fin (auxGraph D cert).m) //
      edges.Nodup ∧ edges.toFinset = (auxMST D cert).edges} :=
  let run := collectSelectedFlags flags.val (List.finRange (auxGraph D cert).m)
  have hv : run.val = (List.finRange (auxGraph D cert).m).filter flags.val := collectSelectedFlags_val _ _
  ⟨⟨run.val,by rw [hv]; exact (List.nodup_finRange _).filter _,by
    ext e
    rw [List.mem_toFinset,hv,List.mem_filter,← flags.property e]
    simp⟩,run.trace⟩

theorem buildAuxTreeEdgeList_cost {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (flags : {flags : Fin (auxGraph D cert).m → Bool // ∀ e, flags e = true ↔ e ∈ (auxMST D cert).edges}) :
    (buildAuxTreeEdgeList D cert flags).cost ≤ 3*(auxGraph D cert).m := by
  have h := collectSelectedFlags_cost flags.val (List.finRange (auxGraph D cert).m)
  simp only [List.length_finRange] at h
  exact h

/-- Algorithm 7 owner coordinates on the doubled input `2^7 G0`, computed by the
full traced Section 7 pipeline. -/
noncomputable def ownerCoordinateProvider :
    Comp {coordinate : Fin (scaledPosGraph G0 7).n → ℝ //
      ∀ v, coordinate v = J data.decomp cert v} :=
  let D := data.decomp
  Comp.bind (buildOwnerCompanionConstruction G0 7 data cert) fun companion =>
  Comp.bind (constructAuxiliaryGraph D cert data.pivotFlags data.pivotFlags_spec
    data.originalTreeEdges data.originalTreeEdges_spec exponent hP) fun aux =>
  Comp.bind (buildAuxiliaryRootRadii D cert companion.vertices) fun radii =>
  Comp.bind (buildAuxiliaryTreeMembership D cert aux.graph.original aux.graph.original_eq
    data.originalTreeEdges data.originalTreeEdges_spec) fun flags =>
  Comp.bind (buildAuxTreeEdgeList D cert flags) fun treeEdges =>
  Comp.bind (buildStoredRootedTree (auxMST D cert) (auxRoot D cert) treeEdges.val
    treeEdges.property.1 treeEdges.property.2) fun rooted =>
  Comp.bind (buildStoredPhysicalOwnerPreprocessing aux.graph hmst radii.val.2 radii.val.1
    companion.auxiliaryRadii.rawr companion.auxiliaryRadii.rawR radii.property.2 radii.property.1
    (fun v => by rw [← companion.auxiliaryRadii.lower_scaled v]; norm_num)
    (fun v => by rw [← companion.auxiliaryRadii.upper_scaled v]; norm_num)
    flags.val flags.property rooted.val.depth
    (fun v => by rw [rooted.property]; rfl) rooted.val.parent
    (by rw [rooted.property]; rfl)) fun prep =>
  Comp.bind (castTreeQueries (congrArg forestOfRootedTree rooted.property)
    (buildTreeQueries (forestOfRootedTree rooted.val))) fun treeIndex =>
  Comp.bind (buildAuxProjectionArray D cert companion.vertices) fun projection =>
    computeOwnerCoordinatesFromRuntime prep hmst aux.graph.source aux.graph.target aux.graph.weight
      aux.graph.source_eq aux.graph.target_eq aux.graph.weight_eq treeIndex
      projection.val projection.property

/-- The same computation, also returning the auxiliary edge tables it built, which the outer
hierarchy consumes (stored pruning and name tables). -/
noncomputable def ownerCoordinateProviderWithTables :
    Comp (OwnerCoordinateOutput data.decomp cert) :=
  let D := data.decomp
  Comp.bind (buildOwnerCompanionConstruction G0 7 data cert) fun companion =>
  Comp.bind (constructAuxiliaryGraph D cert data.pivotFlags data.pivotFlags_spec
    data.originalTreeEdges data.originalTreeEdges_spec exponent hP) fun aux =>
  Comp.bind (buildAuxiliaryRootRadii D cert companion.vertices) fun radii =>
  Comp.bind (buildAuxiliaryTreeMembership D cert aux.graph.original aux.graph.original_eq
    data.originalTreeEdges data.originalTreeEdges_spec) fun flags =>
  Comp.bind (buildAuxTreeEdgeList D cert flags) fun treeEdges =>
  Comp.bind (buildStoredRootedTree (auxMST D cert) (auxRoot D cert) treeEdges.val
    treeEdges.property.1 treeEdges.property.2) fun rooted =>
  Comp.bind (buildStoredPhysicalOwnerPreprocessing aux.graph hmst radii.val.2 radii.val.1
    companion.auxiliaryRadii.rawr companion.auxiliaryRadii.rawR radii.property.2 radii.property.1
    (fun v => by rw [← companion.auxiliaryRadii.lower_scaled v]; norm_num)
    (fun v => by rw [← companion.auxiliaryRadii.upper_scaled v]; norm_num)
    flags.val flags.property rooted.val.depth
    (fun v => by rw [rooted.property]; rfl) rooted.val.parent
    (by rw [rooted.property]; rfl)) fun prep =>
  Comp.bind (castTreeQueries (congrArg forestOfRootedTree rooted.property)
    (buildTreeQueries (forestOfRootedTree rooted.val))) fun treeIndex =>
  Comp.bind (buildAuxProjectionArray D cert companion.vertices) fun projection =>
    withAuxTables D cert aux.tables
      (computeOwnerCoordinatesFromRuntime prep hmst aux.graph.source aux.graph.target aux.graph.weight
        aux.graph.source_eq aux.graph.target_eq aux.graph.weight_eq treeIndex
        projection.val projection.property)

theorem ownerCoordinateProviderWithTables_cost :
    (ownerCoordinateProviderWithTables G0 hmst data cert exponent hP).cost =
      (ownerCoordinateProvider G0 hmst data cert exponent hP).cost := by
  simp only [ownerCoordinateProviderWithTables, ownerCoordinateProvider, Comp.bind_cost',
    withAuxTables_cost]

end Provider

private theorem bindRealBound' {α β : Type} (run : Comp α) (next : α → Comp β)
    (A B : ℝ) {C : ℝ} (ha : (run.cost : ℝ)≤A)
    (hb : ∀a,((next a).cost : ℝ)≤B) (hc : A+B≤C) :
    ((Comp.bind run next).cost : ℝ)≤C := by
  rw [Comp.bind_cost',Nat.cast_add]
  exact (add_le_add ha (hb run.val)).trans hc

/-- Absolute coefficient of the Lemma 7.9 owner-coordinate computation. -/
noncomputable def ownerCoordinateConstant : ℝ := 60000000000+11*storedBundleConstant

theorem ownerCoordinateConstant_pos : 0 < ownerCoordinateConstant := by
  unfold ownerCoordinateConstant storedBundleConstant
  linarith [C_atom_setup_pos]

/-- **Lemma 7.9** (recorded work): the owner coordinates `J` of the returned
decomposition and routing certificate are computed in `O(m + n τ(n))`
operations, provided the routing dictionary satisfies its polylogarithmic
size bound (here in the form `(exponent+2)·|dict| ≤ 10^9 n`). -/
theorem ownerCoordinateProvider_cost (G0 : PosGraph)
    {T : SpanningTree (scaledPosGraph G0 7).toMultigraph} (hmst : T.IsMST)
    (data : OwnerConstructionData (scaledPosGraph G0 7) T ((L (scaledPosGraph G0 7).n)^64))
    (cert : RouteCertificate (projectedPivotGraph data.decomp))
    (exponent : ℕ) (hP : cert.P = (2:ℝ)^exponent)
    (hwork : (exponent+2)*cert.dict.length ≤ 1000000000*(scaledPosGraph G0 7).n) :
    ((ownerCoordinateProvider G0 hmst data cert exponent hP).cost : ℝ) ≤
      ownerCoordinateConstant*(((scaledPosGraph G0 7).m : ℝ)+
        ((scaledPosGraph G0 7).n : ℝ)*tau (scaledPosGraph G0 7).n) := by
  have ht := tau_ge_two (scaledPosGraph G0 7).n
  have hn1 : (1 : ℝ) ≤ ((scaledPosGraph G0 7).n : ℝ) := by exact_mod_cast (scaledPosGraph G0 7).n_pos
  have hm0 : (0 : ℝ) ≤ ((scaledPosGraph G0 7).m : ℝ) := Nat.cast_nonneg _
  have hnt : 2*((scaledPosGraph G0 7).n : ℝ) ≤ ((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n) := by nlinarith
  have hna : (auxGraph data.decomp cert).n ≤ (scaledPosGraph G0 7).n := auxN_le_n data.decomp
  have hma : (auxGraph data.decomp cert).m ≤ (scaledPosGraph G0 7).m := auxMultigraph_m_le data.decomp cert
  have hnaR : ((auxGraph data.decomp cert).n : ℝ) ≤ ((scaledPosGraph G0 7).n : ℝ) := by exact_mod_cast hna
  have hmaR : ((auxGraph data.decomp cert).m : ℝ) ≤ ((scaledPosGraph G0 7).m : ℝ) := by exact_mod_cast hma
  have hnaR0 : (0 : ℝ) ≤ ((auxGraph data.decomp cert).n : ℝ) := Nat.cast_nonneg _
  have hmaR0 : (0 : ℝ) ≤ ((auxGraph data.decomp cert).m : ℝ) := Nat.cast_nonneg _
  have hret : data.originalTreeEdges.length ≤ (scaledPosGraph G0 7).n := by
    have h1 : data.originalTreeEdges.length = (T.edges \ data.decomp.cutEdges).card := by
      rw [← data.originalTreeEdges_spec,List.toFinset_card_of_nodup data.originalTreeEdges_nodup]
    have h2 := Finset.card_le_card (Finset.sdiff_subset (s := T.edges) (t := data.decomp.cutEdges))
    have h3 := T.card_edges (scaledPosGraph G0 7).n_pos
    omega
  have hretR : (data.originalTreeEdges.length : ℝ) ≤ ((scaledPosGraph G0 7).n : ℝ) := by exact_mod_cast hret
  have hM : (projectedPivotGraph data.decomp).M ≤ (scaledPosGraph G0 7).m := by
    change (interownerEdgeList data.decomp).length ≤ (scaledPosGraph G0 7).m
    calc (interownerEdgeList data.decomp).length ≤ (List.finRange (scaledPosGraph G0 7).m).length := List.length_filter_le _ _
      _ = (scaledPosGraph G0 7).m := List.length_finRange
  have hMR : ((projectedPivotGraph data.decomp).M : ℝ) ≤ ((scaledPosGraph G0 7).m : ℝ) := by exact_mod_cast hM
  have hworkR : (((exponent+2)*cert.dict.length : ℕ) : ℝ) ≤ 1000000000*((scaledPosGraph G0 7).n : ℝ) := by
    exact_mod_cast hwork
  have hscaledWorkNat : (5*exponent+4)*cert.dict.length ≤ 5000000000*(scaledPosGraph G0 7).n :=by
    nlinarith [hwork]
  have hscaledWorkR : (((5*exponent+4)*cert.dict.length : ℕ) : ℝ) ≤ 5000000000*((scaledPosGraph G0 7).n : ℝ) :=by
    exact_mod_cast hscaledWorkNat
  have htna : tau (auxGraph data.decomp cert).n ≤ (tau (scaledPosGraph G0 7).n) := tau_mono hna
  have hcharge : (physicalRadiusFingerCharge (Nat.clog 2 (16*data.decomp.h+2)) : ℝ) ≤ 700*(tau (scaledPosGraph G0 7).n) :=
    physicalRadiusFingerCharge_le_tau (scaledPosGraph G0 7).n
  have hjump : (Nat.clog 2 (16*data.decomp.h+2) : ℝ) ≤ 64*((scaledPosGraph G0 7).n : ℝ)+261 := by
    have := physicalRadiusJump_le_linear (scaledPosGraph G0 7).n
    exact_mod_cast this
  have hX : atomLocalLogFactor ((L (scaledPosGraph G0 7).n)^64) ≤ 10*(tau (scaledPosGraph G0 7).n) := by
    have h := log_log_L64_le_tau (scaledPosGraph G0 7).n
    unfold atomLocalLogFactor
    push_cast
    exact h
  have hK : 0 ≤ storedBundleConstant := by unfold storedBundleConstant; linarith [C_atom_setup_pos]
  have hκ : (treeQueryOverhead : ℝ) = 30 := by norm_num [treeQueryOverhead]
  unfold ownerCoordinateProvider
  -- companion construction
  refine bindRealBound' _ _ (68*((scaledPosGraph G0 7).n : ℝ)+4) ((53*((scaledPosGraph G0 7).m : ℝ)+(5000000000+14)*((scaledPosGraph G0 7).n : ℝ)+4)+(10*((scaledPosGraph G0 7).n : ℝ)+1)+(5*((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ))+(3*((scaledPosGraph G0 7).m : ℝ))+(66*((scaledPosGraph G0 7).n : ℝ)+3)+(605*((scaledPosGraph G0 7).m : ℝ)+1305*((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)+599*((scaledPosGraph G0 7).n : ℝ)+2098)+(33000*((scaledPosGraph G0 7).n : ℝ)+33000)+(5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun companion => ?_) ?_
  · have h := buildOwnerCompanionConstruction_cost_linear G0 7 data cert
    exact_mod_cast h
  -- auxiliary graph
  refine bindRealBound' _ _ (53*((scaledPosGraph G0 7).m : ℝ)+(5000000000+14)*((scaledPosGraph G0 7).n : ℝ)+4) ((10*((scaledPosGraph G0 7).n : ℝ)+1)+(5*((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ))+(3*((scaledPosGraph G0 7).m : ℝ))+(66*((scaledPosGraph G0 7).n : ℝ)+3)+(605*((scaledPosGraph G0 7).m : ℝ)+1305*((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)+599*((scaledPosGraph G0 7).n : ℝ)+2098)+(33000*((scaledPosGraph G0 7).n : ℝ)+33000)+(5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun aux => ?_) (le_of_eq (by ring))
  · have h := constructAuxiliaryGraph_cost data.decomp cert data.pivotFlags data.pivotFlags_spec
      data.originalTreeEdges data.originalTreeEdges_spec exponent hP
    have hR : ((constructAuxiliaryGraph data.decomp cert data.pivotFlags data.pivotFlags_spec
        data.originalTreeEdges data.originalTreeEdges_spec exponent hP).cost : ℝ) ≤
        12*((scaledPosGraph G0 7).n : ℝ)+43*((scaledPosGraph G0 7).m : ℝ)+(data.originalTreeEdges.length : ℝ)+3*((projectedPivotGraph data.decomp).M : ℝ)+
        ((auxGraph data.decomp cert).n : ℝ)+7*((auxGraph data.decomp cert).m : ℝ)+
        (((5*exponent+4)*cert.dict.length : ℕ) : ℝ)+4 := by
      exact_mod_cast h
    linarith
  -- auxiliary root radii
  refine bindRealBound' _ _ (10*((scaledPosGraph G0 7).n : ℝ)+1) ((5*((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ))+(3*((scaledPosGraph G0 7).m : ℝ))+(66*((scaledPosGraph G0 7).n : ℝ)+3)+(605*((scaledPosGraph G0 7).m : ℝ)+1305*((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)+599*((scaledPosGraph G0 7).n : ℝ)+2098)+(33000*((scaledPosGraph G0 7).n : ℝ)+33000)+(5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun radii => ?_) (le_of_eq (by ring))
  · have h := buildAuxiliaryRootRadii_cost data.decomp cert companion.vertices
    have hR : ((buildAuxiliaryRootRadii data.decomp cert companion.vertices).cost : ℝ) ≤
        10*((auxGraph data.decomp cert).n : ℝ)+1 := by exact_mod_cast h
    linarith
  -- tree membership
  refine bindRealBound' _ _ (5*((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)) ((3*((scaledPosGraph G0 7).m : ℝ))+(66*((scaledPosGraph G0 7).n : ℝ)+3)+(605*((scaledPosGraph G0 7).m : ℝ)+1305*((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)+599*((scaledPosGraph G0 7).n : ℝ)+2098)+(33000*((scaledPosGraph G0 7).n : ℝ)+33000)+(5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun flags => ?_) (le_of_eq (by ring))
  · have h := buildAuxiliaryTreeMembership_cost data.decomp cert aux.graph.original
      aux.graph.original_eq data.originalTreeEdges data.originalTreeEdges_spec
    have hR := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast at hR
    linarith
  -- tree edge list
  refine bindRealBound' _ _ (3*((scaledPosGraph G0 7).m : ℝ)) ((66*((scaledPosGraph G0 7).n : ℝ)+3)+(605*((scaledPosGraph G0 7).m : ℝ)+1305*((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)+599*((scaledPosGraph G0 7).n : ℝ)+2098)+(33000*((scaledPosGraph G0 7).n : ℝ)+33000)+(5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun treeEdges => ?_) (le_of_eq (by ring))
  · have h := buildAuxTreeEdgeList_cost data.decomp cert flags
    have hR : ((buildAuxTreeEdgeList data.decomp cert flags).cost : ℝ) ≤ 3*((auxGraph data.decomp cert).m : ℝ) := by
      exact_mod_cast h
    linarith
  -- rooted auxiliary tree
  refine bindRealBound' _ _ (66*((scaledPosGraph G0 7).n : ℝ)+3) ((605*((scaledPosGraph G0 7).m : ℝ)+1305*((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)+599*((scaledPosGraph G0 7).n : ℝ)+2098)+(33000*((scaledPosGraph G0 7).n : ℝ)+33000)+(5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun rooted => ?_) (le_of_eq (by ring))
  · have h := buildStoredRootedTree_cost (auxMST data.decomp cert) (auxRoot data.decomp cert) treeEdges.val
      treeEdges.property.1 treeEdges.property.2
    have hR : ((buildStoredRootedTree (auxMST data.decomp cert) (auxRoot data.decomp cert) treeEdges.val
        treeEdges.property.1 treeEdges.property.2).cost : ℝ) ≤
        66*((auxGraph data.decomp cert).n : ℝ)+3 := by exact_mod_cast h
    linarith
  -- physical preprocessing
  refine bindRealBound' _ _ (605*((scaledPosGraph G0 7).m : ℝ)+1305*((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)+599*((scaledPosGraph G0 7).n : ℝ)+2098) ((33000*((scaledPosGraph G0 7).n : ℝ)+33000)+(5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun prep => ?_) (le_of_eq (by ring))
  · refine (buildStoredPhysicalOwnerPreprocessing_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    have h1 : ((auxGraph data.decomp cert).n : ℝ)*tau (auxGraph data.decomp cert).n ≤ ((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n) :=
      mul_le_mul hnaR htna (by linarith [tau_ge_two (auxGraph data.decomp cert).n]) (by linarith)
    have h2 : (87+(physicalRadiusFingerCharge (Nat.clog 2 (16*data.decomp.h+2)) : ℝ))*((auxGraph data.decomp cert).n : ℝ) ≤
        (87+700*(tau (scaledPosGraph G0 7).n))*((scaledPosGraph G0 7).n : ℝ) := by
      apply mul_le_mul (by linarith) hnaR hnaR0 (by linarith)
    nlinarith
  -- tree-query index
  refine bindRealBound' _ _ (33000*((scaledPosGraph G0 7).n : ℝ)+33000) ((5*((scaledPosGraph G0 7).n : ℝ))+((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun treeIndex => ?_) (le_of_eq (by ring))
  · rw [castTreeQueries_cost]
    have h := buildTreeQueries_cost_le (forestOfRootedTree rooted.val)
    have hR : ((buildTreeQueries (forestOfRootedTree rooted.val)).cost : ℝ) ≤
        1100*(treeQueryOverhead : ℝ)*(((auxGraph data.decomp cert).n : ℝ)+1) := by exact_mod_cast h
    rw [hκ] at hR
    linarith
  -- projection array
  refine bindRealBound' _ _ (5*((scaledPosGraph G0 7).n : ℝ)) (((48000000000*(((scaledPosGraph G0 7).m : ℝ)+((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n))+5*((scaledPosGraph G0 7).n : ℝ)+1+220949*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((scaledPosGraph G0 7).m : ℝ)+4*((scaledPosGraph G0 7).n : ℝ)+storedBundleConstant*((scaledPosGraph G0 7).m : ℝ)+storedBundleConstant*(11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)))))) ?_ (fun projection => ?_) (le_of_eq (by ring))
  · have h := buildAuxProjectionArray_cost data.decomp cert companion.vertices
    exact_mod_cast h
  -- scheduler and coordinates
  · have hc := computeOwnerCoordinatesFromRuntime_cost prep hmst aux.graph.source aux.graph.target
      aux.graph.weight aux.graph.source_eq aux.graph.target_eq aux.graph.weight_eq treeIndex
      projection.val projection.property
    have hp := prepareOwnerRuntime_cost_local_term prep hmst aux.graph.source aux.graph.target
      aux.graph.weight aux.graph.source_eq aux.graph.target_eq aux.graph.weight_eq treeIndex
    have hl := buildStoredLocalBundleTable_cost_le prep.atoms.components prep.vertices prep.edgeBuckets
      aux.graph.source aux.graph.target aux.graph.weight aux.graph.source_eq aux.graph.target_eq
      aux.graph.weight_eq hmst (fun v=>prep.atoms.values.lookup v)
    have hpR : ((prepareOwnerRuntime prep hmst aux.graph.source aux.graph.target aux.graph.weight
        aux.graph.source_eq aux.graph.target_eq aux.graph.weight_eq treeIndex).cost : ℝ) ≤
        ((buildStoredLocalBundleTable prep.atoms.components prep.vertices prep.edgeBuckets
          aux.graph.source aux.graph.target aux.graph.weight aux.graph.source_eq aux.graph.target_eq
          aux.graph.weight_eq hmst (fun v=>prep.atoms.values.lookup v)).cost : ℝ)+
        (20*(treeQueryOverhead : ℝ)+220349)*(((scaledPosGraph G0 7).n : ℝ)+1)+56*((auxGraph data.decomp cert).m : ℝ) := by
      exact_mod_cast hp
    rw [hκ] at hpR hc
    have hXn : ((scaledPosGraph G0 7).n : ℝ)*((tau (scaledPosGraph G0 7).n)+atomLocalLogFactor ((L (scaledPosGraph G0 7).n)^64)) ≤ 11*(((scaledPosGraph G0 7).n : ℝ)*(tau (scaledPosGraph G0 7).n)) := by nlinarith
    have hKX := mul_le_mul_of_nonneg_left hXn hK
    linarith
  -- total
  · have hXn' := hnt
    unfold ownerCoordinateConstant
    nlinarith

end SSSP.Outer
