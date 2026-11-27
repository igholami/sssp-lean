import SSSP.Auxiliary.AtomGraphConstruction
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C)
 (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
 (weight : Fin (auxGraph D cert).m → ℝ)
 (source_eq : ∀ e, source e=(auxGraph D cert).u e)
 (target_eq : ∀ e, target e=(auxGraph D cert).v e)
 (weight_eq : ∀ e, weight e=(auxGraph D cert).w e)
noncomputable def readStoredAtomEdge (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (e : {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c}) :
 Comp {out : Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ //
   out=canonicalAtomEdge c e} :=
 Comp.bind (Comp.emitN .arrayRead 2
   (⟨(source e.val,target e.val),by rw [source_eq,target_eq]⟩ :
     {ends : Fin (auxGraph D cert).n × Fin (auxGraph D cert).n //
       ends=((auxGraph D cert).u e.val,(auxGraph D cert).v e.val)})) fun ends =>
 have hm := (mem_atomEdgeListOf_iff D cert c e.val).mp e.property
 have hu : ends.val.1∈atomOf D cert c := by rw [ends.property]; exact hm.2.1
 have hv : ends.val.2∈atomOf D cert c := by rw [ends.property]; exact hm.2.2
 Comp.bind (readAtomVertexPosition C packed c ends.val.1 hc hu) fun src =>
 Comp.bind (readAtomVertexPosition C packed c ends.val.2 hc hv) fun dst =>
 Comp.bind (Comp.emit .arrayRead
   (⟨weight e.val,weight_eq e.val⟩ : {w : ℝ // w=(auxGraph D cert).w e.val})) fun weight =>
 Comp.pure ⟨(src.val,dst.val,weight.val),by
   apply Prod.ext
   · apply Fin.ext
     exact src.property.trans (congrArg (fun v=>(atomVertList D cert c).idxOf v) (congrArg Prod.fst ends.property))
   · apply Prod.ext
     · apply Fin.ext
       exact dst.property.trans (congrArg (fun v=>(atomVertList D cert c).idxOf v) (congrArg Prod.snd ends.property))
     · exact weight.property⟩

theorem readStoredAtomEdge_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (e : {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c}) :
 (readStoredAtomEdge C packed source target weight source_eq target_eq weight_eq c hc e).cost = 5 := by
 change 2+(1+(1+(1+0)))=5
 norm_num

noncomputable def materializeStoredAtomEdges (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 List {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c} →
 Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ) →
 Comp (Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ))
 | [],acc => Comp.pure acc
 | e::es,acc => Comp.bind (readStoredAtomEdge C packed source target weight source_eq target_eq weight_eq c hc e) fun edge =>
   Comp.bind (Comp.emitN .arrayWrite 3 (acc.push edge.val)) fun next =>
     materializeStoredAtomEdges c hc es next

theorem materializeStoredAtomEdges_val (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (es : List {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c})
 (acc : Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ)) :
 (materializeStoredAtomEdges C packed source target weight source_eq target_eq weight_eq c hc es acc).val.toList =
 acc.toList ++ es.map (canonicalAtomEdge c) := by
 induction es generalizing acc with
 | nil => simp [materializeStoredAtomEdges]
 | cons e es ih =>
   simp only [materializeStoredAtomEdges,Comp.bind_val',Comp.emitN_val]
   rw [ih]
   simp only [Array.toList_push,List.map_cons,List.append_assoc,List.singleton_append]
   rw [(readStoredAtomEdge C packed source target weight source_eq target_eq weight_eq c hc e).val.property]

theorem materializeStoredAtomEdges_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (es : List {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c})
 (acc : Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ)) :
 (materializeStoredAtomEdges C packed source target weight source_eq target_eq weight_eq c hc es acc).cost = 8*es.length := by
 induction es generalizing acc with
 | nil => simp [materializeStoredAtomEdges]
 | cons e es ih =>
   simp only [materializeStoredAtomEdges,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,
     readStoredAtomEdge_cost,ih,List.length_cons]
   omega

end SSSP.Auxiliary
