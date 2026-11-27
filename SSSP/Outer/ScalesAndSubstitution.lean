import SSSP.Outer.OuterHierarchyBounds
import SSSP.Outer.OuterStateConstruction
import SSSP.Outer.PreparedOuterPartition
import SSSP.Outer.PreparedOuterStateGraph
import SSSP.Outer.PreparedNumericOuterPartitionHierarchy
import SSSP.Outer.PreparedNumericOuterForestCost
import SSSP.Outer.NumericOuterSubstitutionCost
import SSSP.Local.Substitution

/-!
# Numerical Scales and Atom Substitution (Section 8.2: Lemma 8.4)

Assembles the final outer ordered hierarchy over `G` by invoking atom substitution
(Lemma 5.15) on the implemented numeric event forests and physical rank/link tables:
- `OuterHierarchyResult`: bundled final outer `StateGraph` and `OrderedHierarchy` (`c0 = 2`).
- `buildOuterHierarchy`: deterministic outer hierarchy builder in `Comp`.
- `outer_logF_bounds`: logarithmic scale factor bounds.
- **Lemma 8.4 (`buildOuterHierarchy_cost_le`)**: deterministic `O(m + N * τ(N))` operation bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

namespace SSSP.Outer

open scoped Classical
open SSSP.Model SSSP.Primitives SSSP.Evaluation SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams

/-! ## Section 5: `OuterHierarchyResult`, `buildOuterHierarchy`, and Cost Bound (Lemma 8.4) -/

section BuildOuterHierarchy

/-- Bundled final outer ordered hierarchy produced by Sections 8.1–8.2 (after substituting all
subthreshold atoms of size `< b` via Lemma 5.15). -/
structure OuterHierarchyResult (G : PosGraph) where
  D_out : StateGraph G.toMultigraph
  N_le : D_out.N ≤ 24 * G.n
  M_le : D_out.M ≤ 96 * G.m + 156 * G.n
  H_out : OrderedHierarchy D_out
  c0_eq : H_out.c0 = 2
  isAnc_root : ∀ r a : Fin H_out.K, H_out.parent r = none → H_out.isAnc a r → a = r
  nativeEntry : Fin G.n → Fin D_out.N
  nativeEntry_proj : ∀ v : Fin G.n, D_out.proj (nativeEntry v) = v
  /-- Every physical geodesic in `G` from `s` to `t` lifts to an equal-length state walk
  from `nativeEntry s` to some copy of `t` (combining Lemmas 8.1 and 5.14). -/
  geodesic_realized : ∀ (s t : Fin G.n) (p : G.toMultigraph.Walk s t),
    (∀ q : G.toMultigraph.Walk s t, p.len ≤ q.len) →
    ∃ y : Fin D_out.N, D_out.proj y = t ∧ ∃ q : D_out.Walk (nativeEntry s) y, q.len = p.len
  /-- No underestimates: every walk in `D_out` respects physical distance. -/
  no_underestimates : ∀ {x y : Fin D_out.N} (q : D_out.Walk x y),
    G.toMultigraph.dist (D_out.proj x) (D_out.proj y) ≤ (q.len : WithTop ℝ)

/-- Execute the retained numeric augmented graph, grid/atom preparation,
classed inner/global union events, normalized graft, physical rank/link
hierarchy and atom substitution. Every stage consumes the preceding arrays. -/
noncomputable def buildOuterHierarchyUsing {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v)
    (buildLocal : (H : PosGraph) → Comp (LocalHierarchyResult H)) :
    Comp (OuterHierarchyResult G) :=
  Comp.bind (buildPreparedOuterStateGraph (hmst:=hmst) (tables:=tables) tree coordinate hc) fun data =>
  Comp.bind (buildPreparedNumericOuterPartitionSource data.values.numericBase.columns data.values.numericBase.witnesses) fun source =>
  let hcuts : ∀e∈tree.cuts,e∈D.cutEdges := fun e he =>by
    rw [←tree.cuts_spec]
    exact List.mem_toFinset.mpr he
  let hcomplete : ∀e∈D.cutEdges,e∈tree.cuts := fun e he =>by
    apply List.mem_toFinset.mp
    rw [tree.cuts_spec]
    exact he
  (buildPreparedNumericOuterPartitionHierarchy source tree.cuts hcuts hcomplete).bindWith fun PH hPH =>
  Comp.bind (substituteAtomsUsing PH buildLocal) fun sub =>
    Comp.pure
      { D_out := sub.D'
        N_le := by
          have h1 := sub.N_le
          have h2 := data.states_le
          change data.values.preparation.radial.state.graph.N≤6*G.n at h2
          omega
        M_le := by
          have h1 := sub.M_le
          have h2 := data.arcs_le
          have h3 := data.states_le
          change data.values.preparation.radial.state.graph.N≤6*G.n at h3
          omega
        H_out := sub.H'
        c0_eq := sub.c0_eq.trans (by rw [hPH];exact buildPreparedNumericOuterPartitionHierarchy_c0 source tree.cuts hcuts hcomplete)
        isAnc_root := sub.isAnc_root
        nativeEntry := fun v =>sub.nativeCopy (data.nativeEntry v)
        nativeEntry_proj := fun v =>by
          rw [sub.proj_eq,sub.oldState_nativeCopy,data.native_projection]
        geodesic_realized := fun s t p hgeo =>by
          obtain ⟨u,hu_proj,w,hw_len⟩ := data.geodesic_realized s t p hgeo
          have hd0 : ((0 : ℝ) : WithTop ℝ)=targetDist G.toMultigraph [(s,0)]
              (data.graph.proj (data.nativeEntry s)) := by
            rw [data.native_projection,targetDist_single,G.toMultigraph.dist_self]
          have htight : ((0+w.len : ℝ) : WithTop ℝ)=targetDist G.toMultigraph [(s,0)] (data.graph.proj u) := by
            rw [zero_add,hw_len,hu_proj,targetDist_single]
            obtain ⟨d,hd,_,⟨pg,hpg⟩,hmin⟩ := G.toMultigraph.dist_eq_coe_of_reachable (G.connected s t)
            rw [hd]
            congr 1
            exact le_antisymm (hgeo pg |>.trans (le_of_eq hpg)) (hmin p)
          obtain ⟨y',hy'_old,w',hw'_len⟩ := sub.splice_tight_walk [(s,0)] w hd0 htight
          exact ⟨y',by rw [sub.proj_eq,hy'_old,hu_proj],w',hw'_len.trans hw_len⟩
        no_underestimates := sub.no_underestimates }

/-- Public constructor with the local backend whose specialized cost bound is proved. -/
noncomputable def buildOuterHierarchy {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    Comp (OuterHierarchyResult G) :=
  buildOuterHierarchyUsing D cert hmst tables tree coordinate hc constructLocalWithStoredSmall

/-- Consume the computed large-local graph and hierarchy throughout atom substitution.
This alternative retains its actual comparison-sort trace; no specialized cost is asserted. -/
noncomputable def buildOuterHierarchyStoredLocal {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    Comp (OuterHierarchyResult G) :=
  buildOuterHierarchyUsing D cert hmst tables tree coordinate hc constructLocalStored

/-- Helper: `outerAtom` size is strictly less than `b`, matching `substituteAtoms_cost_le`. -/
theorem outerPartitionHierarchy_atoms_lt {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (ctx : OuterGridCtx D cert hmst) :
    let PH := outerPartitionHierarchy D cert hmst ctx
    ∀ (p : Fin PH.numParts) (hp : PH.isAtom p = true), (PH.atom p hp).graph.n < b := by
  intro PH p hp
  exact (outerAtomBlock_spec D cert hmst ctx p hp).2.2

/-- All computed part atoms retain the certified subthreshold size bound. -/
theorem preparedOuterPartition_atoms_lt {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (ctx : OuterGridCtx D cert hmst) :
    let PH := (buildPreparedOuterPartition D cert hmst ctx).val
    ∀(p : Fin PH.numParts) (hp : PH.isAtom p = true),(PH.atom p hp).graph.n < b := by
  intro PH p hp
  change (((buildPreparedOuterPartition D cert hmst ctx).val.atom p hp).graph.n < b)
  rw [buildPreparedOuterPartition_atom]
  exact (outerAtomBlock_spec D cert hmst ctx p hp).2.2

set_option maxHeartbeats 2400000 in
/-- **Lemma 8.4 (`lem:outercost`) + Lemma 5.15 (`lem:substitution`) — Combined Deterministic Cost Bound**:
When `b = (L N)^64 < N` and the pivot certificate satisfies the polylog dictionary-size and stretch
bounds of Lemma 6.8 (`cert.dict.length ≤ C_dict * D.A.card * (L N)^2`, `cert.P ≤ C_P * (L N)^d_P`),
`buildOuterHierarchy` runs in deterministic `O(m + N * τ(N))` operations! -/
theorem buildOuterHierarchy_cost_le {G : PosGraph} {T : SpanningTree G.toMultigraph}
    (hN : (L G.n) ^ 64 < G.n)
    (D : OwnerDecomp G T ((L G.n) ^ 64))
    (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)
    (C_dict C_P d_P : ℕ) (hCP : 1 ≤ C_P) (hdP : 1 ≤ d_P)
    (hdict : cert.dict.length ≤ C_dict * D.A.card * (L G.n) ^ 2)
    (hP_le : cert.P ≤ (C_P : ℝ) * ((L G.n : ℝ) ^ d_P))
    (tables : AuxEdgeTables D cert) (tree : StoredOwnerTreeData D)
    (coordinate : Fin G.n → ℝ) (hc : ∀ v, coordinate v = J D cert v) :
    let Kexp : ℕ := 220 + d_P + Nat.clog 2 (C_P + 2)
    let C_outer : ℝ :=
      1000000+4*(C_dict : ℝ)+2*outerGridConstant C_dict Kexp+
        numericOuterForestConstant C_dict Kexp+120*C_sub
    ((buildOuterHierarchy D cert hmst tables tree coordinate hc).cost : ℝ) ≤
      C_outer * ((G.m : ℝ) + (G.n : ℝ) * tau G.n) := by
  intro Kexp C_outer
  let data := (buildPreparedOuterStateGraph (hmst:=hmst) (tables:=tables) tree coordinate hc).val
  let source := (buildPreparedNumericOuterPartitionSource data.values.numericBase.columns data.values.numericBase.witnesses).val
  let hcuts : ∀e∈tree.cuts,e∈D.cutEdges := fun e he =>by
    rw [←tree.cuts_spec]
    exact List.mem_toFinset.mpr he
  let hcomplete : ∀e∈D.cutEdges,e∈tree.cuts := fun e he =>by
    apply List.mem_toFinset.mp
    rw [tree.cuts_spec]
    exact he
  let PH := (buildPreparedNumericOuterPartitionHierarchy source tree.cuts hcuts hcomplete).val
  have hcard : tree.cuts.length=D.cutEdges.card := by
    rw [←List.toFinset_card_of_nodup tree.cuts_nodup,tree.cuts_spec]
  have hinitial := buildOuterStateGraphAndThreshold_cost_le_numeric D cert hmst tables tree coordinate hc
  rw [←buildPreparedOuterStateGraph_cost tree coordinate hc] at hinitial
  have hsource := buildPreparedNumericOuterPartitionSource_cost_physical hN D cert hmst C_dict C_P d_P hCP hdP hdict hP_le
    tree coordinate hc data.values.numericBase.columns data.values.numericBase.witnesses
  have hforest := buildPreparedNumericOuterForest_cost_physical hN D cert hmst C_dict C_P d_P hCP hdP hdict hP_le
    source tree.cuts hcuts hcard
  have hh := buildPreparedNumericOuterPartitionHierarchy_cost source tree.cuts hcuts hcomplete
  have hhR := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hhR
  have hsub := numericOuterSubstitution_cost_physical G data.graph PH data.states_le data.arcs_le
    (buildPreparedNumericOuterPartitionHierarchy_atoms_lt source tree.cuts hcuts hcomplete)
  have hn : (data.graph.N : ℝ)≤6*(G.n : ℝ) := by exact_mod_cast data.states_le
  have hm : (data.graph.M : ℝ)≤8*(G.m : ℝ)+9*(G.n : ℝ) := by exact_mod_cast data.arcs_le
  have hn1 : (1 : ℝ)≤G.n := by exact_mod_cast G.n_pos
  have hn0 : (0 : ℝ)≤G.n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ)≤G.m := Nat.cast_nonneg _
  have ht := tau_ge_two G.n
  have hnt := mul_le_mul_of_nonneg_left ht hn0
  have hsize : 70000*((data.graph.N : ℝ)+(data.graph.M : ℝ)+1)≤
      560000*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
    nlinarith only [hn,hm,hn1,hnt]
  have hdict_n : (cert.dict.length : ℝ)≤4*(C_dict : ℝ)*((G.m : ℝ)+(G.n : ℝ)*tau G.n) := by
    have hA := D.A_card_le
    have hpiv := pivot_polylog_le_linear G.n hN
    have hL1 := L_ge_one G.n
    have h210 : (L G.n)^2≤(L G.n)^10 := Nat.pow_le_pow_right hL1 (by norm_num)
    have hnat : cert.dict.length≤4*C_dict*G.n := by
      calc cert.dict.length≤C_dict*D.A.card*(L G.n)^2 := hdict
        _ ≤ C_dict*(2*(1+G.n/(L G.n)^64))*(L G.n)^10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) h210
        _ =2*C_dict*((1+G.n/(L G.n)^64)*(L G.n)^10) := by ring
        _ ≤2*C_dict*(2*G.n) := Nat.mul_le_mul_left _ hpiv
        _ =4*C_dict*G.n := by ring
    have hr : (cert.dict.length : ℝ)≤4*(C_dict : ℝ)*(G.n : ℝ) := by exact_mod_cast hnat
    have hc0 : (0 : ℝ)≤4*(C_dict : ℝ) := by positivity
    have hle : (G.n : ℝ)≤(G.m : ℝ)+(G.n : ℝ)*tau G.n := by
      nlinarith only [hnt,hn0,hm0]
    exact hr.trans (mul_le_mul_of_nonneg_left hle hc0)
  have hcost : (buildOuterHierarchy D cert hmst tables tree coordinate hc).cost=
      (buildPreparedOuterStateGraph (hmst:=hmst) (tables:=tables) tree coordinate hc).cost+
      (buildPreparedNumericOuterPartitionSource data.values.numericBase.columns data.values.numericBase.witnesses).cost+
      (buildPreparedNumericOuterPartitionHierarchy source tree.cuts hcuts hcomplete).cost+
      (substituteAtoms PH).cost := by
    simp only [buildOuterHierarchy,buildOuterHierarchyUsing,Comp.bind_cost',Comp.bindWith_cost,Comp.pure_cost,add_zero,Nat.add_assoc]
    rfl
  rw [hcost]
  push_cast
  dsimp only [C_outer]
  have hS : (0 : ℝ)≤(G.m : ℝ)+(G.n : ℝ)*tau G.n := by
    nlinarith only [hnt,hn0,hm0]
  nlinarith only [hinitial,hsource,hforest,hhR,hsize,hsub,hdict_n,hS]

end BuildOuterHierarchy

end SSSP.Outer
