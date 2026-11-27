import SSSP.Auxiliary.AuxEdgeRecords
import SSSP.Outer.CoordinatePruning
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical

structure StoredOuterEdge (vertices edges names : ℕ) where
  original : Fin edges
  source : Fin vertices
  target : Fin vertices
  weight : ℝ
  macroFlag : Bool
  detour : ℝ
  name : Option (Fin names)

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

noncomputable def storedOuterEdgeSpec (data : AuxEdgeTables D cert) (e : Fin G.m) :
    StoredOuterEdge G.n G.m cert.dict.length :=
  ⟨e,G.u e,G.v e,G.w e,isOuterMacro D cert e,dEdge D cert e,data.names e⟩

/-- Read physical endpoint/weight arrays and the actual routing-name/detour
caches; macroFlag flags are computed by permitted addition/comparison operations. -/
noncomputable def readStoredOuterEdge (data : AuxEdgeTables D cert) (e : Fin G.m) :
    Comp (StoredOuterEdge G.n G.m cert.dict.length) :=
  Comp.bind (Comp.emitN .arrayRead 3 (G.u e,G.v e,G.w e)) fun fields=>
  Comp.bind (readAuxEdgeDetour D cert data e fields.1 fields.2.1) fun detour=>
  Comp.bind (compareAuxMacro detour.1 detour.2 fields.2.2) fun macroFlag=>
  Comp.bind (Comp.emit .arrayRead (data.names e)) fun name=>
    Comp.emitN .arrayWrite 7 ⟨e,fields.1,fields.2.1,fields.2.2,macroFlag,detour.2,name⟩

@[simp] theorem readStoredOuterEdge_val (data : AuxEdgeTables D cert) (e : Fin G.m) :
    (readStoredOuterEdge D cert data e).val=storedOuterEdgeSpec D cert data e := by
  simp only [readStoredOuterEdge,Comp.bind_val',Comp.emitN_val,Comp.emit_val,readAuxEdgeDetour_val,
    compareAuxMacro_semantic D cert data e,storedOuterEdgeSpec]

theorem readStoredOuterEdge_cost (data : AuxEdgeTables D cert) (e : Fin G.m) :
    (readStoredOuterEdge D cert data e).cost≤20 := by
  have hd:=readAuxEdgeDetour_cost D cert data e (G.u e) (G.v e)
  have hm:=compareAuxMacro_cost (readAuxEdgeDetour D cert data e (G.u e) (G.v e)).val.1
    (readAuxEdgeDetour D cert data e (G.u e) (G.v e)).val.2 (G.w e)
  simp only [readStoredOuterEdge,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,Comp.emit_cost]
  omega

noncomputable def keepStoredOuterEdge {vertices edges names : ℕ} (coordinate : Fin vertices→ℝ)
    (edge : StoredOuterEdge vertices edges names) : Comp Bool :=
  Comp.bind (Comp.emit .branch edge.macroFlag) fun macroFlag=>
    if macroFlag then Comp.pure true else
      Comp.bind (Comp.emit .arrayRead (coordinate edge.source)) fun left=>
      Comp.bind (Comp.emit .arrayRead (coordinate edge.target)) fun right=>
      Comp.bind (Comp.realAdd left right) fun sum=>
      Comp.bind (Comp.realAdd sum edge.detour) fun bound=>Comp.realLe edge.weight bound

theorem keepStoredOuterEdge_cost {vertices edges names : ℕ} (coordinate : Fin vertices→ℝ)
    (edge : StoredOuterEdge vertices edges names) : (keepStoredOuterEdge coordinate edge).cost≤6 := by
  unfold keepStoredOuterEdge
  cases h:edge.macroFlag <;>
    simp [Comp.bind_cost',Comp.emit_val,Comp.emit_cost,h,Comp.pure_cost,
      Comp.realAdd_cost,Comp.realLe_cost]

@[simp] theorem keepStoredOuterEdge_spec (data : AuxEdgeTables D cert) (coordinate : Fin G.n→ℝ)
    (hc : ∀v,coordinate v=J D cert v) (e : Fin G.m) :
    (keepStoredOuterEdge coordinate (storedOuterEdgeSpec D cert data e)).val=keepOuterPrunedEdge D cert e := by
  simp only [keepStoredOuterEdge,storedOuterEdgeSpec,Comp.bind_val',Comp.emit_val,Comp.realAdd_val,hc]
  cases h:isOuterMacro D cert e <;> simp [h,keepOuterPrunedEdge,Comp.realLe,Comp.emit_val] <;> rfl

noncomputable def scanStoredOuterEdges (data : AuxEdgeTables D cert) (coordinate : Fin G.n→ℝ) :
    List (Fin G.m)→Comp (List (StoredOuterEdge G.n G.m cert.dict.length))
  | []=>Comp.pure []
  | e::rest=>Comp.bind (Comp.emit .arrayRead e) fun e=>
      Comp.bind (readStoredOuterEdge D cert data e) fun edge=>
      Comp.bind (keepStoredOuterEdge coordinate edge) fun keep=>
      Comp.bind (Comp.emit .branch keep) fun keep=>
      Comp.bind (scanStoredOuterEdges data coordinate rest) fun tail=>
        if keep then Comp.emit .arrayWrite (edge::tail) else Comp.pure tail

@[simp] theorem scanStoredOuterEdges_val (data : AuxEdgeTables D cert) (coordinate : Fin G.n→ℝ)
    (hc : ∀v,coordinate v=J D cert v) (edges : List (Fin G.m)) :
    (scanStoredOuterEdges D cert data coordinate edges).val=
      (edges.filter (keepOuterPrunedEdge D cert)).map (storedOuterEdgeSpec D cert data) := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
    simp only [scanStoredOuterEdges,Comp.bind_val',Comp.emit_val,readStoredOuterEdge_val,
      keepStoredOuterEdge_spec D cert data coordinate hc]
    cases h:keepOuterPrunedEdge D cert e <;> simp [h,ih]

theorem scanStoredOuterEdges_cost (data : AuxEdgeTables D cert) (coordinate : Fin G.n→ℝ)
    (edges : List (Fin G.m)) : (scanStoredOuterEdges D cert data coordinate edges).cost≤30*edges.length := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
    have hr:=readStoredOuterEdge_cost D cert data e
    have hk:=keepStoredOuterEdge_cost coordinate (readStoredOuterEdge D cert data e).val
    simp only [scanStoredOuterEdges,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
    cases h:(keepStoredOuterEdge coordinate (readStoredOuterEdge D cert data e).val).val <;>
      simp only [h,Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

/-- Retain the actual edge records, including the routed name pointers needed
by name-minimum compression; the canonical list appears only in the certificate. -/
noncomputable def buildStoredOuterPrunedEdges (data : AuxEdgeTables D cert)
    (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v) :
    Comp {records : List (StoredOuterEdge G.n G.m cert.dict.length) //
      records=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data)} :=
  let run:=scanStoredOuterEdges D cert data coordinate (List.finRange G.m)
  ⟨⟨run.val,scanStoredOuterEdges_val D cert data coordinate hc _⟩,run.trace⟩

theorem buildStoredOuterPrunedEdges_cost (data : AuxEdgeTables D cert)
    (coordinate : Fin G.n→ℝ) (hc : ∀v,coordinate v=J D cert v) :
    (buildStoredOuterPrunedEdges D cert data coordinate hc).cost≤30*G.m := by
  exact (scanStoredOuterEdges_cost D cert data coordinate (List.finRange G.m)).trans (by simp)

/-- Sequence the real owner-coordinate computation before the physical edge
scan, retaining its actual routed names and detour values for outer assembly. -/
noncomputable def computeCoordinatesAndStoreOuterEdges (data : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n→ℝ // ∀v,coordinate v=J D cert v}) :
    Comp {records : List (StoredOuterEdge G.n G.m cert.dict.length) //
      records=(outerPrunedEdgeList D cert).map (storedOuterEdgeSpec D cert data)} :=
  Comp.bind coordinates fun coordinates=>
    buildStoredOuterPrunedEdges D cert data coordinates.val coordinates.property

theorem computeCoordinatesAndStoreOuterEdges_cost (data : AuxEdgeTables D cert)
    (coordinates : Comp {coordinate : Fin G.n→ℝ // ∀v,coordinate v=J D cert v}) :
    (computeCoordinatesAndStoreOuterEdges D cert data coordinates).cost≤coordinates.cost+30*G.m := by
  simp only [computeCoordinatesAndStoreOuterEdges,Comp.bind_cost']
  exact Nat.add_le_add_left
    (buildStoredOuterPrunedEdges_cost D cert data coordinates.val.val coordinates.val.property) _

end SSSP.Outer
