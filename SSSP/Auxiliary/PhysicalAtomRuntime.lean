import SSSP.Auxiliary.PhysicalRadiusRuntime
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def buildPhysicalAtomEdges
 (width : Fin (auxGraph D cert).n → ℝ)
 (hw : ∀v,v≠auxRoot D cert → width v=qVal D cert v) :
 Comp {es : List (Fin (auxGraph D cert).m) // es.Nodup ∧ es.toFinset=atomEdgeSet D cert ∧
   es=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert))} := by
 let test := testAtomEdge (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v (auxGraph D cert).w width
 let run := scanPreprocessingEdges test (List.finRange (auxGraph D cert).m)
 have ht : ∀e,(test e).val=true ↔ e∈atomEdgeSet D cert := by
   intro e
   rw [testAtomEdge_val]
   have hmem : e∈atomEdgeSet D cert ↔ isAtomEdge D cert e :=
     ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
   rw [hmem]
   by_cases hu : (auxGraph D cert).u e=auxRoot D cert
   · simp [hu,isAtomEdge]
   by_cases hv : (auxGraph D cert).v e=auxRoot D cert
   · simp [hv,isAtomEdge]
   simp only [isAtomEdge,hw _ hu,hw _ hv]
 have he : run.val=(List.finRange (auxGraph D cert).m).filter
     (fun e=>decide (e∈atomEdgeSet D cert)) := by
   rw [scanPreprocessingEdges_val]
   apply List.filter_congr
   intro e he
   cases hb : (test e).val
   · have hn : e∉atomEdgeSet D cert := fun h=>by have := (ht e).mpr h; simp [hb] at this
     simp [hn]
   · simp [(ht e).mp hb]
 have hnd : run.val.Nodup := by rw [he]; exact (List.nodup_finRange _).filter _
 have hs : run.val.toFinset=atomEdgeSet D cert := by
   ext e
   rw [List.mem_toFinset,he,List.mem_filter]
   simp only [List.mem_finRange,true_and,decide_eq_true_eq]
 exact {val := ⟨run.val,hnd,hs,he⟩,trace := run.trace}

theorem buildPhysicalAtomEdges_cost (width : Fin (auxGraph D cert).n → ℝ)
 (hw : ∀v,v≠auxRoot D cert → width v=qVal D cert v) :
 (buildPhysicalAtomEdges width hw).cost≤17*(auxGraph D cert).m := by
 exact (scanPreprocessingEdges_cost _ _ 15 (testAtomEdge_cost _ _ _ _ _)).trans (by simp)

noncomputable def buildPhysicalAtomComponents (width : Fin (auxGraph D cert).n → ℝ)
 (hw : ∀v,v≠auxRoot D cert → width v=qVal D cert v) :
 Comp {C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert) //
   C.edges=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert))} :=
 Comp.bind (buildPhysicalAtomEdges width hw) fun es =>
 Comp.bind (buildGraphComponentData (auxGraph D cert).toMultigraph es.val) fun components =>
 Comp.pure ⟨⟨es.val,es.property.1,es.property.2.1,components,
   atomComponentRepresentative_eq D cert es.val es.property.2.1 components⟩,es.property.2.2⟩

theorem buildPhysicalAtomComponents_cost (width : Fin (auxGraph D cert).n → ℝ)
 (hw : ∀v,v≠auxRoot D cert → width v=qVal D cert v) :
 ((buildPhysicalAtomComponents width hw).cost : ℝ)≤
 137*(((auxGraph D cert).m : ℝ)+(auxGraph D cert).n*tau (auxGraph D cert).n) := by
 let es := buildPhysicalAtomEdges width hw
 have he : (es.cost : ℝ)≤17*(auxGraph D cert).m := by exact_mod_cast buildPhysicalAtomEdges_cost width hw
 have hc := buildGraphComponentData_cost (auxGraph D cert).toMultigraph (auxGraph D cert).n_pos es.val.val
 have hn : es.val.val.length≤(auxGraph D cert).m := by
   simpa only [Fintype.card_fin] using es.val.property.1.length_le_card
 have hnr : (es.val.val.length : ℝ)≤(auxGraph D cert).m := by exact_mod_cast hn
 have hnt : (0:ℝ)≤(auxGraph D cert).n*tau (auxGraph D cert).n :=
   mul_nonneg (Nat.cast_nonneg _) (tau_pos _).le
 unfold buildPhysicalAtomComponents
 simp only [Comp.bind_cost',Comp.pure_cost,Nat.cast_add,Nat.cast_zero,add_zero]
 change (es.cost : ℝ)+((buildGraphComponentData (auxGraph D cert).toMultigraph es.val.val).cost : ℝ)≤_
 linarith

structure PhysicalAtomRuntime where
 radii : PhysicalGraphPieceRuntime D cert
 classification : PhysicalRadiusRuntime radii
 values : PhysicalRadiusValueCache (D := D) (cert := cert)
 components : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert)
 ordered : components.edges=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert))

noncomputable def buildPhysicalAtomRuntime
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v) :
 Comp (PhysicalAtomRuntime (D := D) (cert := cert)) :=
 Comp.bind (buildPhysicalGraphPieceRuntime D cert lower upper rawLower rawUpper hl hu hrl hru) fun radii =>
 Comp.bind (buildPhysicalRadiusRuntime radii) fun classification =>
 Comp.bind (buildPhysicalRadiusValueCache radii classification) fun values =>
 Comp.bind (buildPhysicalAtomComponents (fun v=>(values.lookup v).width)
   (fun v hv=>(values.lookup v).width_spec hv)) fun components =>
 Comp.pure ⟨radii,classification,values,components.val,components.property⟩

theorem buildPhysicalAtomRuntime_cost (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v) :
 ((buildPhysicalAtomRuntime lower upper rawLower rawUpper hl hu hrl hru).cost : ℝ) ≤
 464 * (((auxGraph D cert).m : ℝ) + (auxGraph D cert).n * tau (auxGraph D cert).n) +
 (53 + (physicalRadiusFingerCharge (Nat.clog 2 (16*D.h+2)) : ℝ)) * (auxGraph D cert).n +
 8 * Nat.clog 2 (16*D.h+2) + 10 := by
 let radii := (buildPhysicalGraphPieceRuntime D cert lower upper rawLower rawUpper hl hu hrl hru).val
 let classification := (buildPhysicalRadiusRuntime radii).val
 let values := (buildPhysicalRadiusValueCache radii classification).val
 have hg := buildPhysicalGraphPieceRuntime_cost D cert lower upper rawLower rawUpper hl hu hrl hru
 have hr : ((buildPhysicalRadiusRuntime radii).cost : ℝ) ≤
     ((45 + physicalRadiusFingerCharge (Nat.clog 2 (16*D.h+2))) * (auxGraph D cert).n +
     27 * radii.components.edges.length + 8 * Nat.clog 2 (16*D.h+2) + 10 : ℕ) := by
   exact_mod_cast buildPhysicalRadiusRuntime_cost radii
 have hv : ((buildPhysicalRadiusValueCache radii classification).cost : ℝ) ≤ 8*(auxGraph D cert).n := by
   exact_mod_cast buildPhysicalRadiusValueCache_cost radii classification
 have ha := buildPhysicalAtomComponents_cost (fun v => (values.lookup v).width)
   (fun v hv => (values.lookup v).width_spec hv)
 have hlens : radii.components.edges.length ≤ (auxGraph D cert).m := by
   simpa only [Fintype.card_fin] using radii.components.edges_nodup.length_le_card
 have hlen : (radii.components.edges.length : ℝ) ≤ (auxGraph D cert).m := by exact_mod_cast hlens
 have htau : 0 ≤ (auxGraph D cert).n * tau (auxGraph D cert).n :=
   mul_nonneg (Nat.cast_nonneg _) (tau_pos _).le
 unfold buildPhysicalAtomRuntime
 simp only [Comp.bind_cost',Comp.pure_cost,Nat.cast_add,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat] at hr ⊢
 change ((buildPhysicalGraphPieceRuntime D cert lower upper rawLower rawUpper hl hu hrl hru).cost : ℝ) +
   (((buildPhysicalRadiusRuntime radii).cost : ℝ) + (((buildPhysicalRadiusValueCache radii classification).cost : ℝ) +
   (((buildPhysicalAtomComponents (fun v => (values.lookup v).width)
    (fun v hv => (values.lookup v).width_spec hv)).cost : ℝ) + 0))) ≤ _
 linarith

end SSSP.Auxiliary
