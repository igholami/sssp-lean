import SSSP.Auxiliary.OwnerAtomKeys
import SSSP.Primitives.WordMaximum
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure OwnerWidthKey where
 vertex : Fin (auxGraph D cert).n
 nonroot : vertex≠auxRoot D cert
 piece : Fin (auxGraph D cert).n
 piece_eq : piece=graphPieceRep D cert vertex
 q : ℕ
 q_eq : q=qIdx D cert vertex
 q_lt : q<21*(auxGraph D cert).n+1
 u : ℕ
 u_eq : u=uIdx D cert vertex
 u_lt : u<21*(auxGraph D cert).n+1
 width : ℝ
 width_eq : width=qVal D cert vertex

variable (data : PhysicalAtomRuntime (D := D) (cert := cert))

noncomputable def readOwnerWidthKey (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
 Comp {key : OwnerWidthKey (D := D) (cert := cert) // key.vertex=v} :=
 Comp.bind (Comp.emit .arrayRead
   (⟨data.radii.components.components.representative v,congrFun data.radii.components.representative_spec v⟩ :
     {out : Fin (auxGraph D cert).n // out=graphPieceRep D cert v})) fun piece =>
 Comp.bind (Comp.emitN .arrayRead 2
   (⟨data.classification.indices v,data.classification.indices_nonroot data.radii v hv⟩ :
     {out : ℕ×ℕ // out=(qIdx D cert v,uIdx D cert v)})) fun indices =>
 Comp.bind (Comp.emit .arrayRead
   (⟨(data.values.lookup v).width,(data.values.lookup v).width_spec hv⟩ :
     {out : ℝ // out=qVal D cert v})) fun width =>
 let key : OwnerWidthKey (D := D) (cert := cert) := {
   vertex := v
   nonroot := hv
   piece := piece.val
   piece_eq := piece.property
   q := indices.val.1
   q_eq := congrArg Prod.fst indices.property
   q_lt := by rw [indices.property]; exact (ownerGridIndex_bounds v hv).1
   u := indices.val.2
   u_eq := congrArg Prod.snd indices.property
   u_lt := by rw [indices.property]; exact (ownerGridIndex_bounds v hv).2
   width := width.val
   width_eq := width.property
 }
 Comp.emitN .arrayWrite 5 ⟨key,rfl⟩

theorem readOwnerWidthKey_cost (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
 (readOwnerWidthKey data v hv).cost=9 := by
 simp only [readOwnerWidthKey,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost]

noncomputable def readOwnerWidthKeysList :
 (vs : List (Fin (auxGraph D cert).n)) → (∀v∈vs,v≠auxRoot D cert) →
 Comp (List (OwnerWidthKey (D := D) (cert := cert)))
 | [],_ => Comp.pure []
 | v::vs,hmem => Comp.bind (readOwnerWidthKeysList vs (fun w hw=>hmem w (List.mem_cons_of_mem _ hw))) fun tail =>
   Comp.bind (readOwnerWidthKey data v (hmem v List.mem_cons_self)) fun key =>
     Comp.emit .arrayWrite (key.val::tail)

theorem readOwnerWidthKeysList_vertices (vs : List (Fin (auxGraph D cert).n))
 (hmem : ∀v∈vs,v≠auxRoot D cert) :
 (readOwnerWidthKeysList data vs hmem).val.map OwnerWidthKey.vertex=vs := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   simp only [readOwnerWidthKeysList,Comp.bind_val',Comp.emit_val,List.map_cons]
   rw [(readOwnerWidthKey data v (hmem v List.mem_cons_self)).val.property,ih]

theorem readOwnerWidthKeysList_cost (vs : List (Fin (auxGraph D cert).n))
 (hmem : ∀v∈vs,v≠auxRoot D cert) :
 (readOwnerWidthKeysList data vs hmem).cost=10*vs.length := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   simp only [readOwnerWidthKeysList,Comp.bind_cost',readOwnerWidthKey_cost,Comp.emit_cost,ih,List.length_cons]
   omega

noncomputable def buildOwnerWidthKeys : Comp (List (OwnerWidthKey (D := D) (cert := cert))) :=
 let run := filterRootCatalog (auxRoot D cert) (List.finRange (auxGraph D cert).n)
 have hmem : ∀v∈run.val,v≠auxRoot D cert := by
   intro v hv
   rw [filterRootCatalog_val] at hv
   exact of_decide_eq_true (List.mem_filter.mp hv).2
 Comp.bind (⟨⟨run.val,hmem⟩,run.trace⟩ :
   Comp {vs : List (Fin (auxGraph D cert).n) // ∀v∈vs,v≠auxRoot D cert}) fun vertices =>
 readOwnerWidthKeysList data vertices.val vertices.property

theorem buildOwnerWidthKeys_cost : (buildOwnerWidthKeys data).cost≤13*(auxGraph D cert).n := by
 have hf := filterRootCatalog_cost (auxRoot D cert) (List.finRange (auxGraph D cert).n)
 simp only [List.length_finRange] at hf
 let vs := (filterRootCatalog (auxRoot D cert) (List.finRange (auxGraph D cert).n)).val
 have hl : vs.length≤(auxGraph D cert).n := by
   dsimp only [vs]
   rw [filterRootCatalog_val]
   exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := (auxGraph D cert).n))
 unfold buildOwnerWidthKeys
 rw [Comp.bind_cost']
 rw [readOwnerWidthKeysList_cost]
 change (filterRootCatalog (auxRoot D cert) (List.finRange (auxGraph D cert).n)).cost+10*vs.length≤_
 omega

theorem buildOwnerWidthKeys_vertices :
 (buildOwnerWidthKeys data).val.map OwnerWidthKey.vertex=
 (List.finRange (auxGraph D cert).n).filter (fun v=>decide (v≠auxRoot D cert)) := by
 unfold buildOwnerWidthKeys
 rw [Comp.bind_val',readOwnerWidthKeysList_vertices]
 exact filterRootCatalog_val _ _

theorem widthKey_group_vertices
 (xs : List (OwnerWidthKey (D := D) (cert := cert)))
 (hxs : xs.map OwnerWidthKey.vertex=(List.finRange (auxGraph D cert).n).filter
   (fun v=>decide (v≠auxRoot D cert)))
 (c : Fin (auxGraph D cert).n) (hc : graphPieceRep D cert c=c) (hne : c≠auxRoot D cert) (k : ℕ) :
 (((xs.filter (fun key=>decide (key.piece=c ∧ key.q=k))).map OwnerWidthKey.vertex).toFinset)=
 pieceWidthVerts D cert c k := by
 ext v
 constructor
 · intro hv
   rw [List.mem_toFinset,List.mem_map] at hv
   obtain ⟨key,hkey,he⟩ := hv
   have hpair := of_decide_eq_true (List.mem_filter.mp hkey).2
   have hp : graphPieceRep D cert key.vertex=c := key.piece_eq.symm.trans hpair.1
   have hmem : key.vertex∈graphPieceOf D cert c :=
     (graphPieceRep_eq_iff D cert c key.vertex).mp (hc.trans hp.symm)
   have hq : qIdx D cert key.vertex=k := key.q_eq.symm.trans hpair.2
   rw [← he]
   exact Finset.mem_filter.mpr ⟨hmem,hq⟩
 · intro hv
   obtain ⟨hmem,hq⟩ := Finset.mem_filter.mp hv
   have hvn : v≠auxRoot D cert := mem_graphPieceOf_ne_root D cert hne hmem
   have hm : v∈xs.map OwnerWidthKey.vertex := by rw [hxs]; simp [hvn]
   obtain ⟨key,hkey,he⟩ := List.mem_map.mp hm
   have hp : graphPieceRep D cert v=c := (graphPieceRep_eq_of_mem D cert hmem).trans hc
   have hkp : key.piece=c := key.piece_eq.trans ((congrArg (graphPieceRep D cert) he).trans hp)
   have hkq : key.q=k := key.q_eq.trans ((congrArg (qIdx D cert) he).trans hq)
   apply List.mem_toFinset.mpr
   exact List.mem_map.mpr ⟨key,List.mem_filter.mpr ⟨hkey,decide_eq_true ⟨hkp,hkq⟩⟩,he⟩

theorem widthKey_group_max_u
 (xs : List (OwnerWidthKey (D := D) (cert := cert)))
 (hxs : xs.map OwnerWidthKey.vertex=(List.finRange (auxGraph D cert).n).filter
   (fun v=>decide (v≠auxRoot D cert)))
 (c : Fin (auxGraph D cert).n) (hc : graphPieceRep D cert c=c) (hne : c≠auxRoot D cert) (k : ℕ) :
 (wordMaximum OwnerWidthKey.u (xs.filter (fun key=>decide (key.piece=c ∧ key.q=k)))).val=
 (pieceWidthVerts D cert c k).sup (uIdx D cert) := by
 let ys := xs.filter (fun key=>decide (key.piece=c ∧ key.q=k))
 have hset := widthKey_group_vertices xs hxs c hc hne k
 have hi : ys.toFinset.image OwnerWidthKey.vertex=(ys.map OwnerWidthKey.vertex).toFinset := by
   ext v
   simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
 rw [wordMaximum_val]
 change ys.toFinset.sup OwnerWidthKey.u=_
 calc
  _=ys.toFinset.sup ((uIdx D cert) ∘ OwnerWidthKey.vertex) :=
    Finset.sup_congr rfl (fun key hk=>key.u_eq)
  _=(ys.toFinset.image OwnerWidthKey.vertex).sup (uIdx D cert) :=
    (Finset.sup_image _ _ _).symm
  _=(ys.map OwnerWidthKey.vertex).toFinset.sup (uIdx D cert) := by rw [hi]
  _=(pieceWidthVerts D cert c k).sup (uIdx D cert) := congrArg (fun s=>s.sup (uIdx D cert)) hset

noncomputable def buildWidthGroupCellCount
 (xs : List (OwnerWidthKey (D := D) (cert := cert)))
 (hxs : xs.map OwnerWidthKey.vertex=(List.finRange (auxGraph D cert).n).filter
   (fun v=>decide (v≠auxRoot D cert)))
 (c : Fin (auxGraph D cert).n) (hc : graphPieceRep D cert c=c) (hne : c≠auxRoot D cert) (k : ℕ)
 (rows : List (OwnerWidthKey (D := D) (cert := cert)))
 (hrows : rows=xs.filter (fun key=>decide (key.piece=c ∧ key.q=k))) (hrows_ne : rows≠[]) :
 Comp {count : ℕ // count=cellCount D cert c k} :=
 let run := wordMaximum OwnerWidthKey.u rows
 have hmax : run.val=(pieceWidthVerts D cert c k).sup (uIdx D cert) :=
   (congrArg (fun ys : List (OwnerWidthKey (D := D) (cert := cert))=>
     (wordMaximum OwnerWidthKey.u ys).val) hrows).trans (widthKey_group_max_u xs hxs c hc hne k)
 have hset : (rows.map OwnerWidthKey.vertex).toFinset=pieceWidthVerts D cert c k :=
   (congrArg (fun ys : List (OwnerWidthKey (D := D) (cert := cert))=>
     (ys.map OwnerWidthKey.vertex).toFinset) hrows).trans (widthKey_group_vertices xs hxs c hc hne k)
 have hoccupied : (pieceWidthVerts D cert c k).Nonempty := by
   cases hr : rows with
   | nil => exact False.elim (hrows_ne hr)
   | cons key rest =>
     refine ⟨key.vertex,?_⟩
     rw [← hset,hr]
     simp
 Comp.bind (⟨⟨run.val,hmax⟩,run.trace⟩ : Comp {bound : ℕ // bound=(pieceWidthVerts D cert c k).sup (uIdx D cert)}) fun bound =>
 Comp.bind (Comp.emit .wordSub (⟨bound.val-k,rfl⟩ : {difference : ℕ // difference=bound.val-k})) fun difference =>
 Comp.emit .wordShift ⟨2^difference.val,by
   simp only [cellCount,if_pos hoccupied]
   rw [difference.property,bound.property]⟩

theorem buildWidthGroupCellCount_cost
 (xs : List (OwnerWidthKey (D := D) (cert := cert)))
 (hxs : xs.map OwnerWidthKey.vertex=(List.finRange (auxGraph D cert).n).filter
   (fun v=>decide (v≠auxRoot D cert)))
 (c : Fin (auxGraph D cert).n) (hc : graphPieceRep D cert c=c) (hne : c≠auxRoot D cert) (k : ℕ)
 (rows : List (OwnerWidthKey (D := D) (cert := cert)))
 (hrows : rows=xs.filter (fun key=>decide (key.piece=c ∧ key.q=k))) (hrows_ne : rows≠[]) :
 (buildWidthGroupCellCount xs hxs c hc hne k rows hrows hrows_ne).cost=4*rows.length+2 := by
 unfold buildWidthGroupCellCount
 rw [Comp.bind_cost',Comp.bind_cost']
 change (wordMaximum OwnerWidthKey.u rows).cost+(1+1)=_
 rw [wordMaximum_cost]

end SSSP.Auxiliary
