import SSSP.Auxiliary.AuxInterownerPacking
import SSSP.Auxiliary.AuxDetourDictionary
import SSSP.Auxiliary.AuxVertexPacking
import SSSP.Primitives.IndexMembership
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

structure AuxEdgeTables where
  pivots : Fin G.n → Bool
  pivots_correct : ∀ v, pivots v = true ↔ v ∈ D.A
  forest : Fin G.m → Bool
  forest_correct : ∀ e, forest e = true ↔ e ∈ T.edges \ D.cutEdges
  names : Fin G.m → Option (Fin cert.dict.length)
  names_correct : ∀ e (he : D.owner (G.u e) ≠ D.owner (G.v e)),
    names e = some (cert.certIdx (edgeProjIdx D e he))
  detours : AuxDetourDictionary cert
  vertices : AuxVertexPacking D

noncomputable def buildAuxEdgeTables (pivots : Fin G.n → Bool)
    (hp : ∀ v, pivots v = true ↔ v ∈ D.A)
    (forestEdges : List (Fin G.m)) (hf : forestEdges.toFinset = T.edges \ D.cutEdges)
    (interowner : InterownerEdgeArray D) (detours : AuxDetourDictionary cert) (vertices : AuxVertexPacking D) :
    Comp (AuxEdgeTables D cert) := by
  let forest := buildIndexMembership forestEdges
  let names := buildPhysicalCertNames D cert interowner
  exact {val := {
      pivots := pivots
      pivots_correct := hp
      forest := forest.val
      forest_correct := by
        intro e
        rw [buildIndexMembership_val,← List.mem_toFinset,hf]
      names := names.val
      names_correct := buildPhysicalCertNames_interowner D cert interowner
      detours := detours
      vertices := vertices }, trace := forest.trace ++ names.trace}

noncomputable def readAuxEdgeDetour (data : AuxEdgeTables D cert) (e : Fin G.m) (x y : Fin G.n) : Comp (Bool × ℝ) :=
  Comp.bind (Comp.emitN .arrayRead 2 (D.owner x,D.owner y)) fun owners =>
  Comp.bind (Comp.emit .wordCmp (ownerIDsDiffer owners.1 owners.2)) fun inter =>
  Comp.bind (Comp.emit .branch inter) fun inter =>
  if inter then
    Comp.bind (Comp.emit .arrayRead (data.names e)) fun name =>
    match name with
    | none => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun d => Comp.pure (true,d)
    | some i => Comp.bind (data.detours.read i) fun d => Comp.pure (true,d)
  else Comp.bind (Comp.emit .realZero (0 : ℝ)) fun d => Comp.pure (false,d)

theorem readAuxEdgeDetour_val (data : AuxEdgeTables D cert) (e : Fin G.m) :
    (readAuxEdgeDetour D cert data e (G.u e) (G.v e)).val = (isInterowner D e,dEdge D cert e) := by
  simp only [readAuxEdgeDetour,Comp.bind_val',Comp.emitN_val,Comp.emit_val]
  simp only [ownerIDsDiffer,decide_eq_true_eq]
  by_cases he : D.owner (G.u e) ≠ D.owner (G.v e)
  · rw [if_pos he,data.names_correct e he]
    simp only [Comp.bind_val',Comp.emit_val,AuxDetourDictionary.read_val,Comp.pure_val]
    have hi : isInterowner D e = true := by
      unfold isInterowner
      exact decide_eq_true he
    rw [hi,dEdge,lambdaEdge,dif_pos he,RouteCertificate.certWeight]
  · rw [if_neg he]
    have hs : D.owner (G.u e) = D.owner (G.v e) := not_ne_iff.mp he
    simp only [Comp.bind_val',Comp.emit_val,Comp.pure_val,isInterowner,he,decide_false,
      dEdge_eq_zero_of_intraowner D cert hs]

theorem readAuxEdgeDetour_cost (data : AuxEdgeTables D cert) (e : Fin G.m) (x y : Fin G.n) :
    (readAuxEdgeDetour D cert data e x y).cost ≤ 6 := by
  simp only [readAuxEdgeDetour,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,Comp.emit_cost,Comp.emit_val]
  cases hb : ownerIDsDiffer (D.owner x) (D.owner y) with
  | false => simp [hb,Comp.pure_cost,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  | true =>
    simp only [hb,↓reduceIte,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases data.names e <;> simp only [Comp.bind_cost',Comp.emit_cost,AuxDetourDictionary.read_cost,Comp.pure_cost] <;> omega

noncomputable def compareAuxMacro (inter : Bool) (detour weight : ℝ) : Comp Bool :=
  if inter then Comp.bind (Comp.realAdd detour detour) (Comp.realLt weight) else Comp.pure false

theorem compareAuxMacro_val (inter : Bool) (detour weight : ℝ) :
    (compareAuxMacro inter detour weight).val = (inter && decide (weight < 2 * detour)) := by
  cases inter <;> simp [compareAuxMacro,Comp.bind_val',Comp.realAdd,Comp.realLt,two_mul] <;> rfl

theorem compareAuxMacro_cost (inter : Bool) (detour weight : ℝ) : (compareAuxMacro inter detour weight).cost ≤ 2 := by
  cases inter <;> simp [compareAuxMacro,Comp.bind_cost',Comp.realAdd,Comp.realLt,Comp.emit_cost]
structure AuxPackedEdge where
  original : Fin G.m
  source : Fin (auxN D)
  target : Fin (auxN D)
  weight : ℝ
  tree : Bool

noncomputable def auxPackedEdgeSpec (data : AuxEdgeTables D cert) (e : Fin G.m) : AuxPackedEdge D :=
  {original := e,source := auxProj D (G.u e),target := auxProj D (G.v e),weight := G.w e + dEdge D cert e,tree := data.forest e}

noncomputable def checkAuxOriginalEdge (data : AuxEdgeTables D cert) (e : Fin G.m) : Comp (Option (AuxPackedEdge D)) :=
  Comp.bind (Comp.emitN .arrayRead 3 (G.u e,G.v e,G.w e)) fun fields =>
  Comp.bind (readAuxEdgeDetour D cert data e fields.1 fields.2.1) fun info =>
  Comp.bind (compareAuxMacro info.1 info.2 fields.2.2) fun mac =>
  Comp.bind (Comp.emit .branch mac) fun mac =>
  if mac then Comp.pure none else
    Comp.bind (Comp.emitN .arrayRead 2 (data.pivots fields.1,data.pivots fields.2.1)) fun pivots =>
    Comp.bind (Comp.emit .wordBit (pivots.1 && pivots.2)) fun both =>
    Comp.bind (Comp.emit .branch both) fun both =>
    if both then Comp.pure none else
      Comp.bind (data.vertices.readProjection fields.1) fun x =>
      Comp.bind (data.vertices.readProjection fields.2.1) fun y =>
      Comp.bind (Comp.realAdd fields.2.2 info.2) fun weight =>
      Comp.bind (Comp.emit .arrayRead (data.forest e)) fun tree =>
        Comp.pure (some {original := e,source := x.val,target := y.val,weight := weight,tree := tree})

theorem auxEdgeTables_pivot_eq (data : AuxEdgeTables D cert) (v : Fin G.n) : data.pivots v = decide (v ∈ D.A) := by
  cases hb : data.pivots v with
  | false =>
    have hn : v ∉ D.A := fun h => by have hh := (data.pivots_correct v).mpr h; rw [hb] at hh; cases hh
    simp only [hn,decide_false,hb]
  | true => simp only [(data.pivots_correct v).mp hb,decide_true,hb]

theorem compareAuxMacro_semantic (data : AuxEdgeTables D cert) (e : Fin G.m) :
    (compareAuxMacro (isInterowner D e) (dEdge D cert e) (G.w e)).val = isOuterMacro D cert e := by
  rw [compareAuxMacro_val]
  unfold isInterowner isOuterMacro
  by_cases hi : D.owner (G.u e) ≠ D.owner (G.v e) <;>
    by_cases hw : G.w e < 2 * dEdge D cert e <;> simp [hi,hw]

theorem checkAuxOriginalEdge_val (data : AuxEdgeTables D cert) (e : Fin G.m) :
    (checkAuxOriginalEdge D cert data e).val =
      if keepAuxEdge D cert e then some (auxPackedEdgeSpec D cert data e) else none := by
  have hx := (data.vertices.readProjection (G.u e)).val.property
  have hy := (data.vertices.readProjection (G.v e)).val.property
  simp only [checkAuxOriginalEdge,Comp.bind_val',Comp.emitN_val,Comp.emit_val,readAuxEdgeDetour_val]
  rw [compareAuxMacro_semantic D cert data e]
  cases hm : isOuterMacro D cert e with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Comp.bind_val',Comp.emitN_val,Comp.emit_val]
    rw [auxEdgeTables_pivot_eq D cert data (G.u e),auxEdgeTables_pivot_eq D cert data (G.v e)]
    by_cases hb : G.u e ∈ D.A ∧ G.v e ∈ D.A
    · simp [hb,keepAuxEdge,isOuterRadial,hm]
    · simp [hb,keepAuxEdge,isOuterRadial,hm,Comp.bind_val',Comp.emit_val,
        Comp.realAdd_val,auxPackedEdgeSpec,hx,hy]
  | true => simp [keepAuxEdge,isOuterRadial,hm,Comp.pure_val]

theorem checkAuxOriginalEdge_cost (data : AuxEdgeTables D cert) (e : Fin G.m) :
    (checkAuxOriginalEdge D cert data e).cost ≤ 30 := by
  have hd := readAuxEdgeDetour_cost D cert data e (G.u e) (G.v e)
  have hm := compareAuxMacro_cost
    (readAuxEdgeDetour D cert data e (G.u e) (G.v e)).val.1
    (readAuxEdgeDetour D cert data e (G.u e) (G.v e)).val.2 (G.w e)
  have hx := data.vertices.readProjection_cost (G.u e)
  have hy := data.vertices.readProjection_cost (G.v e)
  simp only [checkAuxOriginalEdge, Comp.bind_cost', Comp.bind_val', Comp.emitN_cost,
    Comp.emitN_val, Comp.emit_cost, Comp.emit_val]
  cases hmac : (compareAuxMacro (readAuxEdgeDetour D cert data e (G.u e) (G.v e)).val.1
    (readAuxEdgeDetour D cert data e (G.u e) (G.v e)).val.2 (G.w e)).val <;> simp only [hmac, Bool.false_eq_true, ↓reduceIte]
  · simp only [Comp.bind_cost', Comp.bind_val', Comp.emitN_cost, Comp.emitN_val,Comp.emit_cost,Comp.emit_val]
    cases hp : data.pivots (G.u e) && data.pivots (G.v e) <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, Comp.bind_cost', Comp.bind_val', Comp.realAdd_cost, Comp.emit_cost, Comp.pure_cost] <;> omega
  · simp only [Comp.pure_cost]
    omega

noncomputable def scanAuxOriginalEdges (data : AuxEdgeTables D cert) :
    List (Fin G.m) → Array (AuxPackedEdge D) → Comp (Array (AuxPackedEdge D))
  | [], out => Comp.pure out
  | e::es, out => Comp.bind (checkAuxOriginalEdge D cert data e) fun result =>
    match result with
    | none => scanAuxOriginalEdges data es out
    | some edge => Comp.bind (Comp.emitN .arrayWrite 5 (out.push edge)) fun next =>
      scanAuxOriginalEdges data es next

theorem scanAuxOriginalEdges_val (data : AuxEdgeTables D cert)
    (es : List (Fin G.m)) (out : Array (AuxPackedEdge D)) :
    (scanAuxOriginalEdges D cert data es out).val.toList = out.toList ++
      (es.filter (keepAuxEdge D cert)).map (auxPackedEdgeSpec D cert data) := by
  induction es generalizing out with
  | nil => simp [scanAuxOriginalEdges,Comp.pure_val]
  | cons e es ih =>
    simp only [scanAuxOriginalEdges,Comp.bind_val',checkAuxOriginalEdge_val]
    cases hk : keepAuxEdge D cert e <;>
      simp [hk,Comp.bind_val',Comp.emitN_val,ih,List.filter_cons,Array.toList_push,List.append_assoc]

theorem scanAuxOriginalEdges_cost (data : AuxEdgeTables D cert)
    (es : List (Fin G.m)) (out : Array (AuxPackedEdge D)) :
    (scanAuxOriginalEdges D cert data es out).cost ≤ 35*es.length := by
  induction es generalizing out with
  | nil => simp [scanAuxOriginalEdges,Comp.pure_cost]
  | cons e es ih =>
    have hc := checkAuxOriginalEdge_cost D cert data e
    simp only [scanAuxOriginalEdges,Comp.bind_cost']
    cases hr : (checkAuxOriginalEdge D cert data e).val with
    | none => have hi := ih out; simp only [List.length_cons]; omega
    | some edge =>
      simp only [hr,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
      have hi := ih (out.push edge)
      simp only [List.length_cons]
      omega
end SSSP.Auxiliary
