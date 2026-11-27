import SSSP.Local.StoredArcClassifier
import SSSP.Local.StateArcCandidates
import SSSP.Local.StateCopyArrays

/-! Filter concretely generated copy-pair candidates with the actual constant-size
arc comparison program. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

noncomputable def filterStoredArcCandidates (tables : StoredRadialTables P) :
    List (StoredArcRecord P) → Comp (List (StoredArcRecord P))
  | [] => Comp.pure []
  | r::rest => Comp.bind (classifyStoredArc P tables r.1 r.2.1 r.2.2) fun keep =>
      Comp.bind (Comp.emit .branch keep) fun keep =>
      Comp.bind (filterStoredArcCandidates tables rest) fun tail =>
        if keep then Comp.emit .arrayWrite (r::tail) else Comp.pure tail

 theorem filterStoredArcCandidates_val (tables : StoredRadialTables P) (candidates : List (StoredArcRecord P)) :
    (filterStoredArcCandidates P tables candidates).val =
      candidates.filter (fun r => (classifyStoredArc P tables r.1 r.2.1 r.2.2).val) := by
  induction candidates with
  | nil => rfl
  | cons r rest ih =>
    simp only [filterStoredArcCandidates,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]
    cases (classifyStoredArc P tables r.1 r.2.1 r.2.2).val <;> rfl

 theorem filterStoredArcCandidates_mem (tables : StoredRadialTables P) (candidates : List (StoredArcRecord P))
    (x y : StateVertex P) (kind : ArcKind G.m) :
    (x,y,kind)∈(filterStoredArcCandidates P tables candidates).val ↔
      (x,y,kind)∈candidates ∧ P.HasArc x y kind := by
  rw [filterStoredArcCandidates_val,List.mem_filter]
  exact and_congr_right (fun _ => classifyStoredArc_correct P tables x y kind)

 theorem filterStoredArcCandidates_cost (tables : StoredRadialTables P) (candidates : List (StoredArcRecord P)) :
    (filterStoredArcCandidates P tables candidates).cost ≤ 63*candidates.length := by
  induction candidates with
  | nil => rfl
  | cons r rest ih =>
    have hc := classifyStoredArc_cost P tables r.1 r.2.1 r.2.2
    simp only [filterStoredArcCandidates,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases (classifyStoredArc P tables r.1 r.2.1 r.2.2).val <;>
      simp [Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

 def edgeArcKinds (e : Fin G.m) : List (ArcKind G.m) :=
  [.intrastate e,.nearTransfer e,.farTransfer e,.pivotRadial e,.macroReset e]

 def buildPhysicalEdgeCandidates (copies : Fin G.n → List (StateVertex P)) (e : Fin G.m) :
    Comp (List (StoredArcRecord P)) :=
  Comp.bind (Comp.emit .arrayRead (G.u e)) fun u =>
  Comp.bind (Comp.emit .arrayRead (G.v e)) fun v =>
  Comp.bind (Comp.emit .arrayRead (copies u)) fun left =>
  Comp.bind (Comp.emit .arrayRead (copies v)) fun right =>
  Comp.bind (addKindCandidates P left right (edgeArcKinds e) []) fun forward =>
    addKindCandidates P right left (edgeArcKinds e) forward

 theorem buildPhysicalEdgeCandidates_mem (copies : Fin G.n → List (StateVertex P))
    (hc : ∀v z,z∈copies v ↔ P.statePhys z=v) (e : Fin G.m) (x y : StateVertex P) (kind : ArcKind G.m) :
    (x,y,kind)∈(buildPhysicalEdgeCandidates P copies e).val ↔
      kind∈edgeArcKinds e ∧ G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e := by
  simp only [buildPhysicalEdgeCandidates,Comp.bind_val',Comp.emit_val,addKindCandidates_mem,
    List.not_mem_nil,false_or,hc,Multigraph.EdgeStep]
  constructor
  · rintro (⟨hx,hy,hk⟩|⟨hx,hy,hk⟩)
    · exact ⟨hk,Or.inl ⟨hx.symm,hy.symm⟩⟩
    · exact ⟨hk,Or.inr ⟨hy.symm,hx.symm⟩⟩
  · rintro ⟨hk,(⟨hx,hy⟩|⟨hy,hx⟩)⟩
    · exact Or.inl ⟨hx.symm,hy.symm,hk⟩
    · exact Or.inr ⟨hx.symm,hy.symm,hk⟩

 theorem hasArc_edgeStep_of_kind (e : Fin G.m) (x y : StateVertex P) (kind : ArcKind G.m)
    (hk : kind∈edgeArcKinds e) (ha : P.HasArc x y kind) :
    G.toMultigraph.EdgeStep (P.statePhys x) (P.statePhys y) e := by
  simp only [edgeArcKinds,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact ha.2.1

noncomputable def buildPhysicalEdgeArcs (tables : StoredRadialTables P)
    (copies : Fin G.n → List (StateVertex P)) (e : Fin G.m) : Comp (List (StoredArcRecord P)) :=
  Comp.bind (buildPhysicalEdgeCandidates P copies e) (filterStoredArcCandidates P tables)

 theorem buildPhysicalEdgeArcs_mem (tables : StoredRadialTables P)
    (copies : Fin G.n → List (StateVertex P)) (hc : ∀v z,z∈copies v ↔ P.statePhys z=v)
    (e : Fin G.m) (x y : StateVertex P) (kind : ArcKind G.m) :
    (x,y,kind)∈(buildPhysicalEdgeArcs P tables copies e).val ↔
      kind∈edgeArcKinds e ∧ P.HasArc x y kind := by
  simp only [buildPhysicalEdgeArcs,Comp.bind_val',filterStoredArcCandidates_mem,
    buildPhysicalEdgeCandidates_mem P copies hc]
  constructor
  · rintro ⟨⟨hk,_⟩,ha⟩; exact ⟨hk,ha⟩
  · rintro ⟨hk,ha⟩; exact ⟨⟨hk,hasArc_edgeStep_of_kind P e x y kind hk ha⟩,ha⟩

end SSSP.Local
