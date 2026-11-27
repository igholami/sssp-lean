import SSSP.Auxiliary.StoredLocalBundleTable
import SSSP.Auxiliary.AtomLocalSetup
import SSSP.Auxiliary.Chronology

/-! Recorded-work bound for the stored local-bundle table of Section 7.4.
Each non-root atom contributes its prepared atom graph, tree-weight scan,
local hierarchy construction, evaluator index and root read; the per-atom
bounds are summed over the disjoint atoms. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (buckets : AtomEdgeBuckets C)
 (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
 (weight : Fin (auxGraph D cert).m → ℝ)
 (source_eq : ∀e,source e=(auxGraph D cert).u e)
 (target_eq : ∀e,target e=(auxGraph D cert).v e)
 (weight_eq : ∀e,weight e=(auxGraph D cert).w e)
 (hmst : T.IsMST)
 (values : ∀c,PhysicalRadiusGridValues (D := D) (cert := cert) c)

/-- The local-hierarchy doubly logarithmic factor of `buildAtomLocal`. -/
noncomputable def atomLocalLogFactor (b : ℕ) : ℝ :=
 1+Real.logb 2 (Real.logb 2 ((b : ℝ)+4))

theorem atomLocalLogFactor_nonneg (b : ℕ) : 0≤atomLocalLogFactor b := by
 unfold atomLocalLogFactor
 have h1 : 1≤Real.logb 2 ((b : ℝ)+4) := by
   rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
   have : (0 : ℝ)≤b := Nat.cast_nonneg b
   norm_num; linarith
 have h2 : 0≤Real.logb 2 (Real.logb 2 ((b : ℝ)+4)) := Real.logb_nonneg (by norm_num) h1
 linarith

/-- Per-atom work scale `m_Y + n_Y (τ(N) + 1 + log log (b + 4))`. -/
noncomputable def atomBundleWork (c : Fin (auxGraph D cert).n) : ℝ :=
 ((atomPosGraph D cert c).m : ℝ)+((atomPosGraph D cert c).n : ℝ)*(tau G.n+atomLocalLogFactor b)

noncomputable def storedBundleConstant : ℝ := 2030+C_atom_setup+300000

private theorem bindRealBound {α β : Type} (run : Comp α) (next : α → Comp β)
 (A B : ℝ) {C : ℝ} (ha : (run.cost : ℝ)≤A)
 (hb : ∀a,((next a).cost : ℝ)≤B) (hc : A+B≤C) :
 ((Comp.bind run next).cost : ℝ)≤C := by
 rw [Comp.bind_cost',Nat.cast_add]
 exact (add_le_add ha (hb run.val)).trans hc

theorem buildStoredPreparedLocalBundle_cost_le (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) (hr : c≠auxRoot D cert)
 (inverse : Array (Fin (auxGraph D cert).n)) (hs : inverse.toList=atomVertList D cert c)
 (hn : (atomPosGraph D cert c).n≤G.n) :
 ((buildStoredPreparedLocalBundle C packed buckets source target weight source_eq target_eq weight_eq
   hmst c hc hr inverse hs (values c)).cost : ℝ)≤storedBundleConstant*atomBundleWork c := by
 set m : ℝ := ((atomPosGraph D cert c).m : ℝ)
 set n : ℝ := ((atomPosGraph D cert c).n : ℝ)
 set X := atomLocalLogFactor b
 have hX := atomLocalLogFactor_nonneg b
 have ht2 := tau_ge_two G.n
 have hm0 : 0≤m := Nat.cast_nonneg _
 have hn1 : 1≤n := by
   have := (atomPosGraph D cert c).n_pos
   dsimp only [n]; exact_mod_cast this
 have htau : tau (atomSubgraph D cert c).n≤tau G.n := tau_mono hn
 have hCa := C_atom_setup_pos
 unfold buildStoredPreparedLocalBundle
 refine bindRealBound _ _ (2030*(m+n*tau G.n))
   ((2*n+1)+1+C_atom_setup*(m+n*X)+33150*(8*n+1)+1) ?_ ?_ ?_
 · have h := buildStoredPreparedAtom_cost C packed buckets source target weight source_eq target_eq
     weight_eq c hc inverse hs
   have hmul : n*tau (atomSubgraph D cert c).n≤n*tau G.n :=
     mul_le_mul_of_nonneg_left htau (by linarith)
   change _≤2030*(((atomSubgraph D cert c).m : ℝ)+((atomSubgraph D cert c).n : ℝ)*
     tau (atomSubgraph D cert c).n) at h
   have e1 : ((atomSubgraph D cert c).m : ℝ)=m := rfl
   have e2 : ((atomSubgraph D cert c).n : ℝ)=n := rfl
   rw [e1,e2] at h
   nlinarith
 · intro prepared
   refine bindRealBound _ _ (2*n+1) (1+C_atom_setup*(m+n*X)+33150*(8*n+1)+1) ?_ ?_ (by linarith)
   · have h := buildAtomDiameter_cost prepared
     have hg : prepared.graph.n=(atomPosGraph D cert c).n := by rw [prepared.graph_eq]
     rw [hg] at h
     dsimp only [n]; exact_mod_cast h
   · intro diameter
     refine bindRealBound _ _ 1 (C_atom_setup*(m+n*X)+33150*(8*n+1)+1) (by simp) ?_ (by linarith)
     intro width
     refine bindRealBound _ _ (C_atom_setup*(m+n*X)) (33150*(8*n+1)+1) ?_ ?_ (by linarith)
     · change ((buildAtomLocalWithWidth hmst c hr width.val width.property _).cost : ℝ)≤_
       rw [buildAtomLocalWithWidth_cost]
       exact buildAtomLocal_cost_le D cert hmst c hr
     · intro actual
       refine bindRealBound _ _ (33150*(8*n+1)) 1 ?_ ?_ (by linarith)
       · have h := buildEvalAux_cost_le actual.val.onh
         have hK : actual.val.onh.K≤2*actual.val.cap.D.N := actual.val.onh.K_le
         have hN : actual.val.cap.D.N≤4*(atomPosGraph D cert c).n := actual.val.cap.N_le
         have hk : (1105*treeQueryOverhead*(actual.val.onh.K+1) : ℕ)≤33150*(8*(atomPosGraph D cert c).n+1) := by
           simp only [treeQueryOverhead]; omega
         have hk' := h.trans hk
         have hr' : ((buildEvalAux actual.val.onh).cost : ℝ)≤((33150*(8*(atomPosGraph D cert c).n+1) : ℕ) : ℝ) := by
           exact_mod_cast hk'
         simpa only [n,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hr'
       · intro aux
         refine bindRealBound _ _ 1 0 ?_ ?_ (by linarith)
         · rw [readNormalizedLocalRoot_cost]; simp
         · intro root; simp
 · unfold storedBundleConstant atomBundleWork
   change 2030*(m+n*tau G.n)+((2*n+1)+1+C_atom_setup*(m+n*X)+33150*(8*n+1)+1)≤
     (2030+C_atom_setup+300000)*(m+n*(tau G.n+X))
   have hnt : 0≤n*tau G.n := by positivity
   have hnX : 0≤n*X := by positivity
   have hn2 : 2*n≤n*tau G.n := by nlinarith
   nlinarith

/-- Contribution of one packed atom row. -/
noncomputable def storedBundleRowCharge (c : Fin (auxGraph D cert).n) : ℝ :=
 2+(if c=auxRoot D cert then 0 else storedBundleConstant*atomBundleWork c+1)

theorem populateLocalBundles_cost_le
 (rows : List {row : Fin (auxGraph D cert).n × Array (Fin (auxGraph D cert).n) // row∈packed.packed.inverses})
 (cache : LocalBundleCache (D := D) (cert := cert) hmst)
 (hrows : ∀row∈rows,(atomPosGraph D cert row.val.1).n≤G.n) :
 ((populateLocalBundles C packed buckets source target weight source_eq target_eq weight_eq hmst
   values rows cache).cost : ℝ)≤(rows.map fun row=>storedBundleRowCharge (D := D) (cert := cert) row.val.1).sum := by
 induction rows generalizing cache with
 | nil => simp [populateLocalBundles]
 | cons row rows ih =>
   have hrow := hrows row (List.mem_cons_self ..)
   have htail : ∀r∈rows,(atomPosGraph D cert r.val.1).n≤G.n :=
     fun r hr=>hrows r (List.mem_cons_of_mem _ hr)
   simp only [List.map_cons,List.sum_cons]
   by_cases hk : decide (row.val.1≠auxRoot D cert)=true
   · have hne : row.val.1≠auxRoot D cert := of_decide_eq_true hk
     have hm : row.val.1∈C.components.representatives := by
       rw [←packed.catalog]
       exact List.mem_map.mpr ⟨row.val,row.property,rfl⟩
     have hc : C.components.representative row.val.1=row.val.1 :=
       (C.components.representatives_mem row.val.1).mp hm
     have hb := buildStoredPreparedLocalBundle_cost_le C packed buckets source target weight
       source_eq target_eq weight_eq hmst values row.val.1 hc hne row.val.2
       (packed.inverse_spec _ _ row.property) hrow
     have hcharge : storedBundleRowCharge (D := D) (cert := cert) row.val.1=
         2+(storedBundleConstant*atomBundleWork row.val.1+1) := by
       simp only [storedBundleRowCharge,if_neg hne]
     rw [hcharge]
     simp only [populateLocalBundles,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ne_eq,hne,
       not_false_eq_true,decide_true,↓reduceDIte]
     · simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Nat.cast_add,Nat.cast_one]
       have hi := ih (Function.update cache ⟨row.val.1,hne⟩ (some (buildStoredPreparedLocalBundle C packed
         buckets source target weight source_eq target_eq weight_eq hmst row.val.1 hc hne row.val.2
         (packed.inverse_spec _ _ row.property) (values row.val.1)).val)) htail
       linarith
   · have he : row.val.1=auxRoot D cert := by
       by_contra h; exact hk (decide_eq_true h)
     have hcharge : storedBundleRowCharge (D := D) (cert := cert) row.val.1=2 := by
       simp only [storedBundleRowCharge,if_pos he,add_zero]
     rw [hcharge]
     simp only [populateLocalBundles,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ne_eq,he,
       not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceDIte]
     · simp only [Nat.cast_add,Nat.cast_one]
       have hi := ih cache htail
       linarith

theorem atomPosGraph_n_le_n (c : Fin (auxGraph D cert).n) : (atomPosGraph D cert c).n≤G.n := by
 rw [atomPosGraph_n_eq]
 have h1 : (atomOf D cert c).card≤(Finset.univ : Finset (Fin (auxGraph D cert).n)).card :=
   Finset.card_le_card (Finset.subset_univ _)
 rw [Finset.card_univ,Fintype.card_fin] at h1
 exact h1.trans (auxN_le_n D)

theorem sum_atomBundleWork_le (hmst : T.IsMST) :
 (∑ c∈atomReps D cert,atomBundleWork (D := D) (cert := cert) c)≤
   (G.m : ℝ)+(G.n : ℝ)*(tau G.n+atomLocalLogFactor b) := by
 have hm := sum_atomPosGraph_m_le D cert
 have hn := sum_atomPosGraph_n_le D cert hmst
 have hmR : (∑ c∈atomReps D cert,((atomPosGraph D cert c).m : ℝ))≤G.m := by exact_mod_cast hm
 have hnR : (∑ c∈atomReps D cert,((atomPosGraph D cert c).n : ℝ))≤G.n := by exact_mod_cast hn
 have hX : 0≤tau G.n+atomLocalLogFactor b := by
   linarith [tau_ge_two G.n,atomLocalLogFactor_nonneg b]
 unfold atomBundleWork
 rw [Finset.sum_add_distrib,←Finset.sum_mul]
 nlinarith

/-- Section 7.4 local preprocessing: building the stored local bundles of all
atoms costs `O(m + N (τ(N) + log log b))` recorded operations. -/
theorem buildStoredLocalBundleTable_cost_le :
 ((buildStoredLocalBundleTable C packed buckets source target weight source_eq target_eq weight_eq
   hmst values).cost : ℝ)≤4*((auxGraph D cert).n : ℝ)+
   storedBundleConstant*((G.m : ℝ)+(G.n : ℝ)*(tau G.n+atomLocalLogFactor b)) := by
 have hpop := populateLocalBundles_cost_le C packed buckets source target weight source_eq target_eq
   weight_eq hmst values packed.packed.inverses.attach (fun _=>none) (fun r _=>atomPosGraph_n_le_n r.val.1)
 have hmap : (packed.packed.inverses.attach.map fun row=>storedBundleRowCharge (D := D) (cert := cert) row.val.1)=
     C.components.representatives.map (storedBundleRowCharge (D := D) (cert := cert)) := by
   rw [←packed.catalog,List.map_map]
   exact List.attach_map_val (f := fun row : Fin (auxGraph D cert).n × Array (Fin (auxGraph D cert).n)=>
     storedBundleRowCharge (D := D) (cert := cert) row.1)
 rw [hmap] at hpop
 have hnd := C.components.representatives_nodup
 rw [←List.sum_toFinset _ hnd] at hpop
 have hcharge : ∀c∈C.components.representatives.toFinset,
     storedBundleRowCharge (D := D) (cert := cert) c≤
       3+(if c∈atomReps D cert then storedBundleConstant*atomBundleWork c else 0) := by
   intro c hc
   unfold storedBundleRowCharge
   by_cases hr : c=auxRoot D cert
   · have hpos : 0≤(if c∈atomReps D cert then storedBundleConstant*atomBundleWork c else 0) := by
       split_ifs
       · unfold storedBundleConstant atomBundleWork
         have := C_atom_setup_pos
         have := atomLocalLogFactor_nonneg b
         have := tau_ge_two G.n
         positivity
       · exact le_refl _
     rw [if_pos hr]; linarith
   · have hm : c∈C.components.representatives := List.mem_toFinset.mp hc
     have hfix : atomRep D cert c=c := by
       have h := (C.components.representatives_mem c).mp hm
       rw [C.representative_spec] at h
       exact h
     have hmem : c∈atomReps D cert :=
       Finset.mem_image.mpr ⟨c,(mem_nonRootVerts_iff D cert c).mpr hr,hfix⟩
     rw [if_neg hr,if_pos hmem]; linarith
 have hsum := Finset.sum_le_sum hcharge
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_mem] at hsum
 have hsub : (∑ c∈C.components.representatives.toFinset∩atomReps D cert,
     storedBundleConstant*atomBundleWork (D := D) (cert := cert) c)≤
     ∑ c∈atomReps D cert,storedBundleConstant*atomBundleWork (D := D) (cert := cert) c := by
   apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
   intro c _ _
   unfold storedBundleConstant atomBundleWork
   have := C_atom_setup_pos
   have := atomLocalLogFactor_nonneg b
   have := tau_ge_two G.n
   positivity
 rw [←Finset.mul_sum,←Finset.mul_sum] at hsub
 have hw := sum_atomBundleWork_le (D := D) (cert := cert) hmst
 have hK : 0≤storedBundleConstant := by unfold storedBundleConstant; linarith [C_atom_setup_pos]
 have hwK := mul_le_mul_of_nonneg_left hw hK
 have hcard : C.components.representatives.toFinset.card≤(auxGraph D cert).n := by
   have := Finset.card_le_card (Finset.subset_univ C.components.representatives.toFinset)
   rwa [Finset.card_univ,Fintype.card_fin] at this
 have hcardR : (C.components.representatives.toFinset.card : ℝ)≤(auxGraph D cert).n := by
   exact_mod_cast hcard
 simp only [nsmul_eq_mul] at hsum
 rw [←Finset.mul_sum] at hsum
 unfold buildStoredLocalBundleTable
 rw [Comp.bind_cost',Comp.emitN_cost,Nat.cast_add]
 change ((auxGraph D cert).n : ℝ)+((populateLocalBundles C packed buckets source target weight source_eq
   target_eq weight_eq hmst values packed.packed.inverses.attach (fun _=>none)).cost : ℝ)≤_
 linarith

end SSSP.Auxiliary
