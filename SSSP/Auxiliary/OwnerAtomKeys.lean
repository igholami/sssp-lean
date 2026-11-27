import SSSP.Auxiliary.PhysicalOwnerPreprocessing
import SSSP.Primitives.PairCountingSort
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

theorem ownerGridIndex_bounds (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
 qIdx D cert v<21*(auxGraph D cert).n+1 ∧ uIdx D cert v<21*(auxGraph D cert).n+1 := by
 have hq := qIdx_lt_gridLen D cert hv
 have hu := uIdx_lt_gridLen D cert hv
 have hc : graphPieceRep D cert v≠auxRoot D cert :=
   mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
 have hl := gridLen_le D cert hc
 have hn : (graphPieceOf D cert (graphPieceRep D cert v)).card≤(auxGraph D cert).n := by
   simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card
     (Finset.subset_univ (graphPieceOf D cert (graphPieceRep D cert v)))
 constructor <;> omega

structure OwnerAtomKey (catalog : AtomCatalog (D := D) (cert := cert)) where
 vertex : Fin (auxGraph D cert).n
 atom : Fin catalog.packed.inverse.size
 atom_eq : catalog.rep atom=vertex
 piece : Fin (auxGraph D cert).n
 piece_eq : piece=graphPieceRep D cert vertex
 tree : Fin (auxGraph D cert).n
 tree_eq : tree=treePieceRoot D cert vertex
 q : ℕ
 q_eq : q=qIdx D cert vertex
 q_lt : q<21*(auxGraph D cert).n+1
 u : ℕ
 u_eq : u=uIdx D cert vertex
 u_lt : u<21*(auxGraph D cert).n+1
 width : ℝ
 width_eq : width=qVal D cert vertex
 upper : ℝ
 upper_eq : upper=auxR D cert vertex

variable (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))

noncomputable def readOwnerAtomKey (hmst : T.IsMST) (v : Fin (auxGraph D cert).n)
 (hmem : v∈atomReps D cert) : Comp {key : OwnerAtomKey data.catalog // key.vertex=v} :=
 have hv : v≠auxRoot D cert := atomRep_ne_root D cert hmst hmem
 have hfix : atomRep D cert v=v := by
   obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hmem
   exact atomRep_idemp D cert x
 Comp.bind (readAtomIdentifier data.atoms.components data.catalog v hv) fun id =>
 Comp.bind (Comp.emitN .arrayRead 2
   (⟨(data.atoms.radii.components.components.representative v,data.treePieces.roots.root v),
     Prod.ext (congrFun data.atoms.radii.components.representative_spec v) (data.treePieces.roots.correct v)⟩ :
   {out : Fin (auxGraph D cert).n × Fin (auxGraph D cert).n //
     out=(graphPieceRep D cert v,treePieceRoot D cert v)})) fun topology =>
 Comp.bind (Comp.emitN .arrayRead 2
   (⟨data.atoms.classification.indices v,
      data.atoms.classification.indices_nonroot data.atoms.radii v hv⟩ :
   {out : ℕ×ℕ // out=(qIdx D cert v,uIdx D cert v)})) fun indices =>
 Comp.bind (Comp.emitN .arrayRead 2
   (⟨((data.atoms.values.lookup v).width,data.atoms.radii.upper v),
     Prod.ext ((data.atoms.values.lookup v).width_spec hv) (data.atoms.radii.upper_spec v)⟩ :
   {out : ℝ×ℝ // out=(qVal D cert v,auxR D cert v)})) fun radii =>
 let key : OwnerAtomKey data.catalog := {
   vertex := v
   atom := id.val
   atom_eq := by rw [id.property,data.catalog.rep_atomOfVertex data.atoms.components v hv]; exact hfix
   piece := topology.val.1
   piece_eq := congrArg Prod.fst topology.property
   tree := topology.val.2
   tree_eq := congrArg Prod.snd topology.property
   q := indices.val.1
   q_eq := congrArg Prod.fst indices.property
   q_lt := by rw [indices.property]; exact (ownerGridIndex_bounds v hv).1
   u := indices.val.2
   u_eq := congrArg Prod.snd indices.property
   u_lt := by rw [indices.property]; exact (ownerGridIndex_bounds v hv).2
   width := radii.val.1
   width_eq := congrArg Prod.fst radii.property
   upper := radii.val.2
   upper_eq := congrArg Prod.snd radii.property
 }
 Comp.emitN .arrayWrite 8 ⟨key,rfl⟩

theorem readOwnerAtomKey_cost (hmst : T.IsMST) (v : Fin (auxGraph D cert).n)
 (hmem : v∈atomReps D cert) : (readOwnerAtomKey data hmst v hmem).cost=16 := by
 simp only [readOwnerAtomKey,Comp.bind_cost',readAtomIdentifier_cost,Comp.emitN_cost]

noncomputable def readOwnerAtomKeysList (hmst : T.IsMST) :
 (vs : List (Fin (auxGraph D cert).n)) → (∀v∈vs,v∈atomReps D cert) → Comp (List (OwnerAtomKey data.catalog))
 | [],_ => Comp.pure []
 | v::vs,hmem => Comp.bind (readOwnerAtomKeysList hmst vs (fun w hw=>hmem w (List.mem_cons_of_mem _ hw))) fun tail =>
   Comp.bind (readOwnerAtomKey data hmst v (hmem v List.mem_cons_self)) fun key =>
     Comp.emit .arrayWrite (key.val::tail)

theorem readOwnerAtomKeysList_vertices (hmst : T.IsMST) (vs : List (Fin (auxGraph D cert).n))
 (hmem : ∀v∈vs,v∈atomReps D cert) :
 (readOwnerAtomKeysList data hmst vs hmem).val.map OwnerAtomKey.vertex=vs := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   simp only [readOwnerAtomKeysList,Comp.bind_val',Comp.emit_val,List.map_cons]
   rw [(readOwnerAtomKey data hmst v (hmem v List.mem_cons_self)).val.property,ih]

theorem readOwnerAtomKeysList_cost (hmst : T.IsMST) (vs : List (Fin (auxGraph D cert).n))
 (hmem : ∀v∈vs,v∈atomReps D cert) :
 (readOwnerAtomKeysList data hmst vs hmem).cost=17*vs.length := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   simp only [readOwnerAtomKeysList,Comp.bind_cost',readOwnerAtomKey_cost,Comp.emit_cost,ih,List.length_cons]
   omega

noncomputable def buildOwnerAtomKeys (hmst : T.IsMST) : Comp (List (OwnerAtomKey data.catalog)) :=
 readOwnerAtomKeysList data hmst data.atomPreorder.val (fun v hv=>by
   have h := (congrArg (fun vs : List (Fin (auxGraph D cert).n)=>v∈vs) data.atomPreorder.property).mp hv
   exact of_decide_eq_true (List.mem_filter.mp h).2)

theorem buildOwnerAtomKeys_vertices (hmst : T.IsMST) :
 (buildOwnerAtomKeys data hmst).val.map OwnerAtomKey.vertex=data.atomPreorder.val :=
 readOwnerAtomKeysList_vertices data hmst _ _

theorem buildOwnerAtomKeys_cost (hmst : T.IsMST) :
 (buildOwnerAtomKeys data hmst).cost≤17*(auxGraph D cert).n := by
 have h := readOwnerAtomKeysList_cost data hmst data.atomPreorder.val (fun v hv=>by
   have h := (congrArg (fun vs : List (Fin (auxGraph D cert).n)=>v∈vs) data.atomPreorder.property).mp hv
   exact of_decide_eq_true (List.mem_filter.mp h).2)
 have hl : data.atomPreorder.val.length≤(auxGraph D cert).n := by
   have he := congrArg List.length data.atomPreorder.property
   calc
    _=((auxPreorder D cert).filter (fun v=>decide (v∈atomReps D cert))).length := he
    _≤(auxPreorder D cert).length := List.length_filter_le _ _
    _≤(auxGraph D cert).n := by simpa only [Fintype.card_fin] using (auxPreorder_nodup D cert).length_le_card
 change (readOwnerAtomKeysList data hmst _ _).cost≤_
 rw [h]
 omega

end SSSP.Auxiliary
