import SSSP.Auxiliary.AtomVertexPacking
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

theorem scaledAtomEdges_ordered (width : Fin (auxGraph D cert).n → DyadicRegister 7)
 (hw : ∀v,v≠auxRoot D cert → (width v).denote=qVal D cert v) :
 (buildScaledAtomEdges D cert width hw).val.val =
 (List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert)) := by
 change (scanPreprocessingEdges
   (testScaledAtomEdge (auxRoot D cert) (auxGraph D cert).u (auxGraph D cert).v (auxGraph D cert).w width)
   (List.finRange (auxGraph D cert).m)).val = _
 rw [scanPreprocessingEdges_val]
 apply List.filter_congr
 intro e he
 have hmem : e ∈ atomEdgeSet D cert ↔ isAtomEdge D cert e := by
   exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
 have ht := testScaledAtomEdge_val (auxRoot D cert) (auxGraph D cert).u
   (auxGraph D cert).v (auxGraph D cert).w width e
 by_cases hu : (auxGraph D cert).u e=auxRoot D cert
 · have hf : (testScaledAtomEdge (auxRoot D cert) (auxGraph D cert).u
      (auxGraph D cert).v (auxGraph D cert).w width e).val=false :=
     Bool.eq_false_iff.mpr (fun h=> ((ht.mp h).1 hu))
   simp only [hf,hmem,isAtomEdge,hu,ne_eq,not_true_eq_false,false_and,decide_false]
 by_cases hv : (auxGraph D cert).v e=auxRoot D cert
 · have hf : (testScaledAtomEdge (auxRoot D cert) (auxGraph D cert).u
      (auxGraph D cert).v (auxGraph D cert).w width e).val=false :=
     Bool.eq_false_iff.mpr (fun h=> ((ht.mp h).2.1 hv))
   simp only [hf,hmem,isAtomEdge,hv,ne_eq,not_true_eq_false,false_and,and_false,decide_false]
 have heq : (testScaledAtomEdge (auxRoot D cert) (auxGraph D cert).u
   (auxGraph D cert).v (auxGraph D cert).w width e).val=true ↔ e∈atomEdgeSet D cert := by
   rw [ht]
   rw [hmem]
   simp only [isAtomEdge,hw _ hu,hw _ hv]
 cases hb : (testScaledAtomEdge (auxRoot D cert) (auxGraph D cert).u
   (auxGraph D cert).v (auxGraph D cert).w width e).val
 · have hn : e∉atomEdgeSet D cert := fun h=>by have := heq.mpr h; simp [hb] at this
   simp [hn]
 · simp [(heq.mp hb)]

theorem scaledAtomComponents_edges_ordered (width : Fin (auxGraph D cert).n → DyadicRegister 7)
 (hw : ∀v,v≠auxRoot D cert → (width v).denote=qVal D cert v) :
 (buildScaledAtomComponents D cert width hw).val.edges =
 (List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert)) :=
 scaledAtomEdges_ordered width hw

variable (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))

theorem atomComponent_membership (c v : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 C.components.representative v=c ↔ v∈atomOf D cert c := by
 constructor
 · intro h
   have hh := (C.components.same_iff c v).mp (hc.trans h.symm)
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← C.edges_spec]; exact hh⟩
 · intro h
   have hh := (C.components.same_iff c v).mpr (by rw [C.edges_spec]; exact (Finset.mem_filter.mp h).2)
   exact hh.symm.trans hc

structure AtomEdgeBuckets where
 edges : Fin (auxGraph D cert).n → List (Fin (auxGraph D cert).m)
 exact : ∀c,C.components.representative c=c → edges c=atomEdgeListOf D cert c

noncomputable def buildAtomEdgeBuckets
 (hordered : C.edges=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert))) :
 Comp (AtomEdgeBuckets C) :=
 let run := buildBuckets (fun e=>C.components.representative ((auxGraph D cert).u e)) id C.edges
 {val := ⟨run.val,by
   intro c hc
   rw [buildBuckets_val,List.map_id]
   apply Eq.trans (congrArg (fun es : List (Fin (auxGraph D cert).m) =>
     es.filter (fun e=>decide (C.components.representative ((auxGraph D cert).u e)=c))) hordered)
   rw [List.filter_filter]
   unfold atomEdgeListOf
   apply List.filter_congr
   intro e he
   apply Bool.eq_iff_iff.mpr
   simp only [Bool.and_eq_true,decide_eq_true_eq]
   constructor
   · rintro ⟨hsrc,he⟩
     have hu := (atomComponent_membership C c _ hc).mp hsrc
     have hstep : (auxGraph D cert).EdgeStep ((auxGraph D cert).u e) ((auxGraph D cert).v e) e :=
       Or.inl ⟨rfl,rfl⟩
     have hreach := reachableIn_of_edge he hstep
     have hv : (auxGraph D cert).v e∈atomOf D cert c :=
       Finset.mem_filter.mpr ⟨Finset.mem_univ _,reachableIn_trans (Finset.mem_filter.mp hu).2 hreach⟩
     exact ⟨he,hu,hv⟩
   · rintro ⟨he,hu,hv⟩
     exact ⟨(atomComponent_membership C c _ hc).mpr hu,he⟩⟩,
  trace := run.trace}

theorem buildAtomEdgeBuckets_cost
 (hordered : C.edges=(List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert))) :
 (buildAtomEdgeBuckets C hordered).cost = (auxGraph D cert).n+4*C.edges.length :=
 buildBuckets_cost _ _ _

end SSSP.Auxiliary
