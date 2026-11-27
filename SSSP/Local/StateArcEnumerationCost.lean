import SSSP.Local.StateArcEnumerationConstruction

/-! Explicit linear bounds for actual radial arc enumeration. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

 theorem addSourceCandidates_length (kind : ArcKind G.m) (targets sources : List (StateVertex P))
    (out : List (StoredArcRecord P)) :
    (addSourceCandidates P kind targets sources out).val.length=sources.length*targets.length+out.length := by
  induction sources generalizing out with
  | nil => simp [addSourceCandidates,Comp.pure_val]
  | cons source rest ih =>
    simp only [addSourceCandidates,Comp.bind_val',ih,addTargetCandidates_val,List.length_append,
      List.length_map,List.length_reverse,List.length_cons]
    ring

 theorem addKindCandidates_length (sources targets : List (StateVertex P)) (kinds : List (ArcKind G.m))
    (out : List (StoredArcRecord P)) :
    (addKindCandidates P sources targets kinds out).val.length=
      kinds.length*sources.length*targets.length+out.length := by
  induction kinds generalizing out with
  | nil => simp [addKindCandidates,Comp.pure_val]
  | cons kind rest ih =>
    simp only [addKindCandidates,Comp.bind_val',ih,addSourceCandidates_length,List.length_cons]
    ring

 theorem buildPhysicalEdgeCandidates_length (copies : Fin G.n → List (StateVertex P)) (e : Fin G.m) :
    (buildPhysicalEdgeCandidates P copies e).val.length=10*(copies (G.u e)).length*(copies (G.v e)).length := by
  simp only [buildPhysicalEdgeCandidates,Comp.bind_val',Comp.emit_val,addKindCandidates_length,
    edgeArcKinds,List.length_cons,List.length_nil]
  ring

 theorem buildPhysicalEdgeCandidates_cost (copies : Fin G.n → List (StateVertex P)) (e : Fin G.m) :
    (buildPhysicalEdgeCandidates P copies e).cost=4+10*(copies (G.u e)).length*(copies (G.v e)).length := by
  simp only [buildPhysicalEdgeCandidates,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
    addKindCandidates_cost,edgeArcKinds,List.length_cons,List.length_nil]
  ring

 theorem buildPhysicalEdgeArcs_length (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hb : ∀v,(copies v).length≤4) (e : Fin G.m) : (buildPhysicalEdgeArcs P tables copies e).val.length≤160 := by
  have hl := List.length_filter_le (fun r : StoredArcRecord P =>
    (classifyStoredArc P tables r.1 r.2.1 r.2.2).val) (buildPhysicalEdgeCandidates P copies e).val
  rw [← filterStoredArcCandidates_val,buildPhysicalEdgeCandidates_length] at hl
  have hu := hb (G.u e)
  have hv := hb (G.v e)
  have hm : (copies (G.u e)).length*(copies (G.v e)).length≤16 := Nat.mul_le_mul hu hv
  change (filterStoredArcCandidates P tables (buildPhysicalEdgeCandidates P copies e).val).val.length≤_
  simp only [Nat.mul_assoc] at hl
  omega

 theorem buildPhysicalEdgeArcs_cost (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hb : ∀v,(copies v).length≤4) (e : Fin G.m) : (buildPhysicalEdgeArcs P tables copies e).cost≤10244 := by
  have hf := filterStoredArcCandidates_cost P tables (buildPhysicalEdgeCandidates P copies e).val
  rw [buildPhysicalEdgeCandidates_length] at hf
  have hm : (copies (G.u e)).length*(copies (G.v e)).length≤16 := Nat.mul_le_mul (hb _) (hb _)
  simp only [buildPhysicalEdgeArcs,Comp.bind_cost',buildPhysicalEdgeCandidates_cost,Nat.mul_assoc]
  simp only [Nat.mul_assoc] at hf
  omega

 theorem buildEdgeArcList_length (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hb : ∀v,(copies v).length≤4) (edges : List (Fin G.m)) :
    (buildEdgeArcList P tables copies edges).val.length≤160*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hl := buildPhysicalEdgeArcs_length P tables copies hb e
    simp only [buildEdgeArcList,Comp.bind_val',appendStoredArcs_val,List.length_append,List.length_cons]
    omega

 theorem buildEdgeArcList_cost (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hb : ∀v,(copies v).length≤4) (edges : List (Fin G.m)) :
    (buildEdgeArcList P tables copies edges).cost≤10404*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hc := buildPhysicalEdgeArcs_cost P tables copies hb e
    have hl := buildPhysicalEdgeArcs_length P tables copies hb e
    simp only [buildEdgeArcList,Comp.bind_cost',appendStoredArcs_cost,List.length_cons]
    omega

 theorem buildStoredArcList_cost (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hb : ∀v,(copies v).length≤4) (states : List (StateVertex P)) :
    (buildStoredArcList P tables copies states).cost≤10564*G.m+3*states.length := by
  have he := buildEdgeArcList_cost P tables copies hb (List.finRange G.m)
  have hl := buildEdgeArcList_length P tables copies hb (List.finRange G.m)
  have hs := buildPhaseSwitchArcs_cost P states
  simp only [List.length_finRange] at he hl
  simp only [buildStoredArcList,Comp.bind_cost',appendStoredArcs_cost]
  omega

 theorem enumerateStoredStateArcs_cost (tables : StoredRadialTables P) :
    (enumerateStoredStateArcs P tables).cost≤10564*G.m+81*G.n := by
  let copies := enumerateStateCopies P tables.coordinate tables.coordinate_eq tables.native tables.native_eq
  let states := decodeStateCopies P copies.val
  let buckets := buildStateCopyBuckets P copies.val
  have hc := enumerateStateCopies_cost P tables.coordinate tables.coordinate_eq tables.native tables.native_eq
  have hs := decodeStateCopies_cost P copies.val
  have hl : copies.val.ids.length≤G.n*4 := by
    change (scanRawStateCopies tables.coordinate tables.native (List.finRange (G.n*4))).val.length≤_
    rw [scanRawStateCopies_val]
    simpa only [List.length_finRange] using List.length_filter_le
      (fun raw=>(testRawStateCopy tables.coordinate tables.native raw).val) (List.finRange (G.n*4))
  have hlen : states.val.length=copies.val.ids.length := by
    simp only [states,decodeStateCopies,decodeStateCopiesAux_val,List.length_map,List.length_attach]
  have hb : buckets.cost=G.n+6*copies.val.ids.length := by
    simp only [buckets,buildStateCopyBuckets,Comp.bind_cost',decodeStateCopies_cost,buildBuckets_cost]
    rw [show (decodeStateCopies P copies.val).val.length=copies.val.ids.length from hlen]
    omega
  have ha := buildStoredArcList_cost P tables buckets.val (buildStateCopyBuckets_length P copies.val) states.val
  simp only [enumerateStoredStateArcs,Comp.cost,List.length_append]
  change copies.cost+states.cost+buckets.cost+(buildStoredArcList P tables buckets.val states.val).cost≤_
  change copies.cost≤36*G.n at hc
  change states.cost=2*copies.val.ids.length at hs
  rw [hb,hs]
  rw [hlen] at ha
  omega

end SSSP.Local
