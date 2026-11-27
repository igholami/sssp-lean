import SSSP.Auxiliary.StoredLocalBundleTable
import SSSP.Primitives.NativeEntryCache
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (catalog : AtomCatalog (D := D) (cert := cert))
 (hmst : T.IsMST) (table : StoredLocalBundleTable C hmst)

theorem catalog_rep_fixed (a : Fin catalog.packed.inverse.size) :
 C.components.representative (catalog.rep a)=catalog.rep a := by
 rw [C.representative_spec]
 obtain ⟨v,hv,he⟩:=Finset.mem_image.mp (catalog.rep_mem a)
 rw [←he,atomRep_idemp]

noncomputable def catalogLocalBundle (a : Fin catalog.packed.inverse.size) :
 PreparedLocalBundle (D := D) (cert := cert) hmst (catalog.rep a)
   (atomRep_ne_root D cert hmst (catalog.rep_mem a)) :=
 table.get C hmst ⟨catalog.rep a,atomRep_ne_root D cert hmst (catalog.rep_mem a)⟩
   (catalog_rep_fixed C catalog a)

noncomputable def readOwnerNative (v : LocalBundleKey (D := D) (cert := cert)) :
 Comp {native : Fin (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N //
 native=(catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.nativeEntry
   (atomVertIdx D cert (catalog.rep (catalog.atomOfVertex C v.val v.property)) v.val (by
     rw [catalog.rep_atomOfVertex C];exact mem_atomOf_atomRep D cert v.val))} :=
 let a:=catalog.atomOfVertex C v.val v.property
 have hv : v.val∈atomOf D cert (catalog.rep a) := by
   rw [catalog.rep_atomOfVertex C];exact mem_atomOf_atomRep D cert v.val
 Comp.bind (readAtomIdentifier C catalog v.val v.property) fun id=>
 Comp.bind (readAtomVertexPosition C packed (catalog.rep id.val) v.val
   (catalog_rep_fixed C catalog id.val) (id.property.symm ▸ hv)) fun position=>
 let bundle:=catalogLocalBundle C catalog hmst table id.val
 Comp.bind (Comp.emit .arrayRead (⟨bundle.bundle.cap.nativeEntry position.val,rfl⟩ : {native : Fin bundle.bundle.cap.D.N // native=bundle.bundle.cap.nativeEntry position.val})) fun native=>
 Comp.pure ⟨id.property ▸ native.val,by
   rcases id with ⟨id,he⟩
   cases he
   simp only [native.property]
   change bundle.bundle.cap.nativeEntry position.val=bundle.bundle.cap.nativeEntry _
   congr 1
   apply Fin.ext
   exact position.property⟩
theorem readOwnerNative_cost (v : LocalBundleKey (D := D) (cert := cert)) :
 (readOwnerNative C packed catalog hmst table v).cost=4 := by
 unfold readOwnerNative
 rw [Comp.bind_cost',Comp.bind_cost']
 simp only [readAtomIdentifier_cost,readAtomVertexPosition_cost,Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]

noncomputable def cacheOwnerNatives : List (LocalBundleKey (D := D) (cert := cert)) →
 ((v : LocalBundleKey (D := D) (cert := cert)) → Option (Fin (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N)) →
 Comp ((v : LocalBundleKey (D := D) (cert := cert)) → Option (Fin (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N))
 | [],cache => Comp.pure cache
 | v::vs,cache =>
   Comp.bind (readOwnerNative C packed catalog hmst table v) fun native =>
   Comp.bind (Comp.emit .arrayWrite (Function.update cache v (some native.val))) fun next =>
     cacheOwnerNatives vs next

theorem cacheOwnerNatives_correct (vs : List (LocalBundleKey (D := D) (cert := cert)))
 (cache : (v : LocalBundleKey (D := D) (cert := cert)) → Option (Fin (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N)) :
 ∀v,v∈vs → (cacheOwnerNatives C packed catalog hmst table vs cache).val v=
 some ((readOwnerNative C packed catalog hmst table v).val.val) := by
 induction vs generalizing cache with
 | nil => simp
 | cons x xs ih =>
   intro v hv
   simp only [cacheOwnerNatives,Comp.bind_val',Comp.emit_val]
   by_cases hm : v∈xs
   · exact ih _ v hm
   · have hvx : v=x := (List.mem_cons.mp hv).resolve_right hm
     subst v
     have untouched : ∀(ys : List (LocalBundleKey (D := D) (cert := cert))) (initial : (v : LocalBundleKey (D := D) (cert := cert)) → Option (Fin (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N)),
       x∉ys → (cacheOwnerNatives C packed catalog hmst table ys initial).val x=initial x := by
       intro ys
       induction ys with
       | nil => intro initial hx; rfl
       | cons y ys ih =>
         intro initial hx
         have hxy : x≠y := fun he=>hx (List.mem_cons.mpr (Or.inl he))
         have hrest : x∉ys := fun he=>hx (List.mem_cons.mpr (Or.inr he))
         simp only [cacheOwnerNatives,Comp.bind_val',Comp.emit_val]
         rw [ih _ hrest,Function.update_of_ne hxy]
     rw [untouched _ _ hm,Function.update_self]


theorem cacheOwnerNatives_cost (vs : List (LocalBundleKey (D := D) (cert := cert)))
 (cache : (v : LocalBundleKey (D := D) (cert := cert)) → Option (Fin (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N)) :
 (cacheOwnerNatives C packed catalog hmst table vs cache).cost=5*vs.length := by
 induction vs generalizing cache with
 | nil => rfl
 | cons v vs ih =>
   simp only [cacheOwnerNatives,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,readOwnerNative_cost,ih,List.length_cons]
   omega

structure OwnerNativeCache where
 entries : (v : LocalBundleKey (D := D) (cert := cert)) → Option (Fin
   (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N)
 correct : ∀v,entries v=some (readOwnerNative C packed catalog hmst table v).val.val

noncomputable def buildOwnerNativeCache : Comp (OwnerNativeCache C packed catalog hmst table) :=
 let vertices:=filterRootCatalog (auxRoot D cert) (List.finRange (auxGraph D cert).n)
 have hall : ∀v : LocalBundleKey (D := D) (cert := cert),v.val∈vertices.val := by
   intro v
   rw [filterRootCatalog_val]
   simp [v.property]
 let keys : List (LocalBundleKey (D := D) (cert := cert)) := vertices.val.attach.map
   (fun v=>⟨v.val,by
     have h := (congrArg (fun xs : List (Fin (auxGraph D cert).n)=>v.val∈xs)
       (filterRootCatalog_val (auxRoot D cert) (List.finRange (auxGraph D cert).n))).mp v.property
     exact of_decide_eq_true (List.mem_filter.mp h).2⟩)
 have hkeys : ∀v : LocalBundleKey (D := D) (cert := cert),v∈keys := by
   intro v
   exact List.mem_map.mpr ⟨⟨v.val,hall v⟩,List.mem_attach _ _,Subtype.ext rfl⟩
 Comp.bind (⟨⟨keys,hkeys⟩,vertices.trace⟩ : Comp {ks : List (LocalBundleKey (D := D) (cert := cert)) // ∀v,v∈ks}) fun actual=>
 Comp.bind (Comp.emitN .arrayWrite (auxGraph D cert).n (fun _=>none)) fun initial=>
 let run:=cacheOwnerNatives C packed catalog hmst table actual.val initial
 {val:=⟨run.val,(fun v=>cacheOwnerNatives_correct C packed catalog hmst table actual.val initial v (actual.property v))⟩, trace:=run.trace}

noncomputable def OwnerNativeCache.native
 (cache : OwnerNativeCache C packed catalog hmst table)
 (v : LocalBundleKey (D := D) (cert := cert)) :
 Fin (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.D.N :=
 (cache.entries v).get (by rw [cache.correct v];rfl)

theorem OwnerNativeCache.native_eq
 (cache : OwnerNativeCache C packed catalog hmst table)
 (v : LocalBundleKey (D := D) (cert := cert)) :
 cache.native C packed catalog hmst table v=
 (catalogLocalBundle C catalog hmst table (catalog.atomOfVertex C v.val v.property)).bundle.cap.nativeEntry
   (atomVertIdx D cert (catalog.rep (catalog.atomOfVertex C v.val v.property)) v.val (by
     rw [catalog.rep_atomOfVertex C];exact mem_atomOf_atomRep D cert v.val)) := by
 unfold OwnerNativeCache.native
 simp only [cache.correct,Option.get_some]
 exact (readOwnerNative C packed catalog hmst table v).val.property

theorem buildOwnerNativeCache_cost :
 (buildOwnerNativeCache C packed catalog hmst table).cost≤9*(auxGraph D cert).n := by
 have hf:=filterRootCatalog_cost (auxRoot D cert) (List.finRange (auxGraph D cert).n)
 have hl : (filterRootCatalog (auxRoot D cert) (List.finRange (auxGraph D cert).n)).val.length≤(auxGraph D cert).n := by
   rw [filterRootCatalog_val]
   exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
 unfold buildOwnerNativeCache
 simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,cacheOwnerNatives_cost,List.length_map,List.length_attach]
 have hcache := cacheOwnerNatives_cost C packed catalog hmst table
 simp only [Comp.cost] at hcache hf ⊢
 simp only [hcache,List.length_map,List.length_attach,List.length_finRange] at *
 omega
end SSSP.Auxiliary
