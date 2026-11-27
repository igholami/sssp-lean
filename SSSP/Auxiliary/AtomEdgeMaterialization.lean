import SSSP.Auxiliary.AtomEdgeBuckets
import SSSP.Primitives.PreparedMST
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

theorem vertexPosition_eq_idxOf {n : ℕ} (vs : List (Fin n)) (v : Fin n)
 (hv : v∈vs) (i : ℕ) : vertexPosition i vs v=some (i+vs.idxOf v) := by
 induction vs generalizing i with
 | nil => simp at hv
 | cons x xs ih =>
   by_cases he : v=x
   · subst v; simp [vertexPosition]
   · have hm : v∈xs := List.mem_of_ne_of_mem he hv
     simp only [vertexPosition,if_neg he]
     rw [ih hm]
     simp [List.idxOf_cons_ne xs (Ne.symm he),Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C)

noncomputable def readAtomVertexPosition (c v : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) (hv : v∈atomOf D cert c) :
 Comp {index : Fin (atomSubgraph D cert c).n // index.val=(atomVertList D cert c).idxOf v} :=
 have hkey := (atomComponent_membership C c v hc).mpr hv
 have hmem := (mem_atomVertList_iff D cert c v).mpr hv
 have hi : packed.packed.index v=some ((atomVertList D cert c).idxOf v) := by
   rw [packed.position v,hkey,vertexPosition_eq_idxOf _ _ hmem,Nat.zero_add]
 Comp.bind (Comp.emit .arrayRead
  (⟨packed.packed.index v,hi⟩ : {out : Option ℕ // out=some ((atomVertList D cert c).idxOf v)})) fun stored =>
 let k := stored.val.get (by rw [stored.property]; rfl)
 have hk : k=(atomVertList D cert c).idxOf v := by simp only [k,stored.property,Option.get_some]
 Comp.pure ⟨⟨k,by rw [hk]; exact List.idxOf_lt_length_iff.mpr hmem⟩,hk⟩

theorem readAtomVertexPosition_cost (c v : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) (hv : v∈atomOf D cert c) :
 (readAtomVertexPosition C packed c v hc hv).cost = 1 := by
 unfold readAtomVertexPosition
 simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
 rfl

theorem readAtomVertexPosition_val (c v : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) (hv : v∈atomOf D cert c) :
 (readAtomVertexPosition C packed c v hc hv).val.val.val=(atomVertList D cert c).idxOf v :=
 (readAtomVertexPosition C packed c v hc hv).val.property

noncomputable def canonicalAtomEdge (c : Fin (auxGraph D cert).n)
 (e : {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c}) :
 Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ :=
 let hm := (mem_atomEdgeListOf_iff D cert c e.val).mp e.property
 (⟨(atomVertList D cert c).idxOf ((auxGraph D cert).u e.val),
   List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert c _).mpr hm.2.1)⟩,
  ⟨(atomVertList D cert c).idxOf ((auxGraph D cert).v e.val),
   List.idxOf_lt_length_iff.mpr ((mem_atomVertList_iff D cert c _).mpr hm.2.2)⟩,
  (auxGraph D cert).w e.val)

noncomputable def readAtomEdge (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (e : {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c}) :
 Comp {out : Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ //
   out=canonicalAtomEdge c e} :=
 Comp.bind (Comp.emitN .arrayRead 2
   (⟨((auxGraph D cert).u e.val,(auxGraph D cert).v e.val),rfl⟩ :
     {ends : Fin (auxGraph D cert).n × Fin (auxGraph D cert).n //
       ends=((auxGraph D cert).u e.val,(auxGraph D cert).v e.val)})) fun ends =>
 have hm := (mem_atomEdgeListOf_iff D cert c e.val).mp e.property
 have hu : ends.val.1∈atomOf D cert c := by rw [ends.property]; exact hm.2.1
 have hv : ends.val.2∈atomOf D cert c := by rw [ends.property]; exact hm.2.2
 Comp.bind (readAtomVertexPosition C packed c ends.val.1 hc hu) fun src =>
 Comp.bind (readAtomVertexPosition C packed c ends.val.2 hc hv) fun dst =>
 Comp.bind (Comp.emit .arrayRead
   (⟨(auxGraph D cert).w e.val,rfl⟩ : {w : ℝ // w=(auxGraph D cert).w e.val})) fun weight =>
 Comp.pure ⟨(src.val,dst.val,weight.val),by
   apply Prod.ext
   · apply Fin.ext
     exact src.property.trans (congrArg (fun v=>(atomVertList D cert c).idxOf v) (congrArg Prod.fst ends.property))
   · apply Prod.ext
     · apply Fin.ext
       exact dst.property.trans (congrArg (fun v=>(atomVertList D cert c).idxOf v) (congrArg Prod.snd ends.property))
     · exact weight.property⟩

theorem readAtomEdge_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (e : {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c}) :
 (readAtomEdge C packed c hc e).cost = 5 := by
 change 2+(1+(1+(1+0)))=5
 norm_num

noncomputable def materializeAtomEdges (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c) :
 List {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c} →
 Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ) →
 Comp (Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ))
 | [],acc => Comp.pure acc
 | e::es,acc => Comp.bind (readAtomEdge C packed c hc e) fun edge =>
   Comp.bind (Comp.emitN .arrayWrite 3 (acc.push edge.val)) fun next =>
     materializeAtomEdges c hc es next

theorem materializeAtomEdges_val (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (es : List {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c})
 (acc : Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ)) :
 (materializeAtomEdges C packed c hc es acc).val.toList =
 acc.toList ++ es.map (canonicalAtomEdge c) := by
 induction es generalizing acc with
 | nil => simp [materializeAtomEdges]
 | cons e es ih =>
   simp only [materializeAtomEdges,Comp.bind_val',Comp.emitN_val]
   rw [ih]
   simp only [Array.toList_push,List.map_cons,List.append_assoc,List.singleton_append]
   rw [(readAtomEdge C packed c hc e).val.property]

theorem materializeAtomEdges_cost (c : Fin (auxGraph D cert).n)
 (hc : C.components.representative c=c)
 (es : List {i : Fin (auxGraph D cert).m // i∈atomEdgeListOf D cert c})
 (acc : Array (Fin (atomSubgraph D cert c).n × Fin (atomSubgraph D cert c).n × ℝ)) :
 (materializeAtomEdges C packed c hc es acc).cost = 8*es.length := by
 induction es generalizing acc with
 | nil => simp [materializeAtomEdges]
 | cons e es ih =>
   simp only [materializeAtomEdges,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,
     readAtomEdge_cost,ih,List.length_cons]
   omega

end SSSP.Auxiliary
